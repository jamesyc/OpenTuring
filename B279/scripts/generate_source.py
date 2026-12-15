#!/usr/bin/env python3
"""Transcribe the exact frozen primitive formulas and abstract emitter word.

The Lean proof checks the word's symbolic execution using a proved symbolic
interpreter. This transcriber reads the two native operation nodes in the pinned graph.
"""
from __future__ import annotations
import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def source_text(path: Path) -> str:
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != (
        "3980650b42e7b4c60a7deae93336659415f322bedf62f2b3575ec2287f8765be"
    ):
        raise ValueError("Emitter graph digest differs")
    graph = json.loads(raw)
    # In this graph nodes 47 and 55 are the native push and implication subtrees.
    primitives = {47: 'push', 55: 'imp'}

    @lru_cache(None)
    def flatten(ref):
        if isinstance(ref, str):
            if ref != '3.topwff.inc':
                raise ValueError(f'unrecognized primitive {ref}')
            return ('inc',)
        if ref in primitives:
            return (primitives[ref],)
        a, b = graph['nodes'][ref]
        return flatten(a) + flatten(b)

    word = flatten(graph['extra_root'])
    if len(word) != 877:
        raise ValueError(f"Expected an 877-operation emitter word, found {len(word)}")

    def formula(f):
        op, *xs = f
        if op == 'F':
            return '.F'
        if op in ('N', 'E'):
            return f'(.{op} {xs[0]} {xs[1]})'
        if op == 'Q':
            return f'(.Q {xs[0]} {formula(xs[1])})'
        if op == 'I':
            return f'(.I {formula(xs[0])} {formula(xs[1])})'
        raise ValueError(op)

    out = ['module', 'public import Berkeley_279.Source.Syntax',
           'public import OpenTuring.Calculus.CGB2.Emitter',
           '@[expose] public section', '', 'namespace Berkeley_279.Source', '',
           '/- Generated from the supplied emitter-graph.json. Do not edit by hand. -/']
    for i, f in enumerate(graph['axioms'], 1):
        out.extend([f'def axiom{i} : Formula :=', f'  {formula(f)}', ''])
    out.extend(['def operations : List OpenTuring.Calculus.CGB2.Emitter.Op := ['])
    for n in range(0, len(word), 14):
        suffix = ',' if n + 14 < len(word) else ''
        out.append('  ' + ', '.join('.' + x for x in word[n:n+14]) + suffix)
    out.extend([']', '', 'end Berkeley_279.Source', ''])
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    target = ROOT / 'formalization/Berkeley_279/Source/Data.lean'
    text = source_text(ROOT / 'data/emitter-graph.json')
    if args.write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
    else:
        if target.read_text() != text:
            raise ValueError("Lean source transcription differs")
    print('Exact primitive ASTs and 877-operation word match frozen source.')


if __name__ == '__main__':
    main()
