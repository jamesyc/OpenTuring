#!/usr/bin/env python3
"""Recover the predecessor EXTRA program and compare its edited form with I0-387.

An optional reference table in PDF format can be checked with pdftotext.
"""
from collections import Counter
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

from verify_decoder import opcode as physical

ROOT = Path(__file__).resolve().parents[1]
DATA = (ROOT / 'formalization/I0_387/SourceData.lean').read_text()
PACKED = int(re.search(r'packedBranches : Nat :=\s*(0x[0-9a-f]+)', DATA)[1], 16)
BRANCHES = [((PACKED >> (22*i)) & 2047, (PACKED >> (22*i+11)) & 2047) for i in range(368)]
INC = [36, 55, 90, 85, 72, 73, 86, 69, 121]
DEC = [32, 23, 75, 67, 89, 71, 54, 39, 56]
# Continuation after EXTRA. Addresses use logical path order.
RESUME = '0000'


def check_appendix(pdf):
    document = subprocess.check_output(['pdftotext', '-layout', pdf, '-'], text=True)
    table = {}
    for line in document.splitlines():
        if re.fullmatch(r'(\s+1\d{3}\s+\d+\s+\d+){4}\s*', line):
            values = list(map(int, line.split()))
            for i in range(0, 12, 3):
                key, left, right = values[i:i + 3]
                if key in table:
                    raise ValueError(f"Repeated predecessor appendix branch: {key}")
                table[key] = (left, right)
    if [table[i] for i in range(1000, 1368)] != BRANCHES:
        raise ValueError("Predecessor PDF branch table differs from Lean")


@cache
def decode(path):
    word, node = '', 1367
    while node >= 1000:
        bit = path[len(word):len(word) + 1] or '0'
        word += bit
        node = BRANCHES[node - 1000][int(bit)]
    if path[len(word):].strip('0'):
        raise ValueError(f"Address has nonzero bits after a leaf: {path}")
    return word, node


def cut(path, bit, count):
    for _ in range(count):
        pos = path.rfind(bit)
        path = path[:pos] if pos >= 0 else ''
    return path


def advance(path):
    pos = path.rfind('0')
    return path[:pos] + '1' if pos >= 0 else ''


@cache
def original(path):
    s, q = decode(path)
    if 7 <= q <= 9:
        return 'pure', (cut(s, '1', 10 - q),)
    if q == 24:
        return 'pure', (advance(cut(s, '0', 1)),)
    if q == 33:
        return 'pure', (advance(s),)
    if q == 344:
        return 'h-1', ()
    for n in (0, 1, 2):
        if q - 400*n in INC:
            return '+' + str(INC.index(q - 400*n)), (cut(s, '1', n) if n else advance(s),)
    if q in DEC:
        return '-' + str(DEC.index(q)), (advance(s), advance(cut(s, '0', 1)))
    return '-' + str(DEC.index(q - 600)), (s, advance(s))


@cache
def observable(path):
    visited = set()
    while True:
        s = decode(path)[0]
        tag, succ = original(s)
        if tag != 'pure':
            return s
        if s in visited:
            raise ValueError(f"Cycle in predecessor jump chain at {s}")
        visited.add(s)
        path, = succ


@cache
def old_opcode(path):
    tag, succ = original(observable(path))
    return tag, tuple(map(observable, succ))


class Program:
    """Small assembler for the increment and two-way decrement instructions."""
    def __init__(self):
        self.rows = []

    def node(self, tag, *succ):
        self.rows.append((tag, succ))
        return len(self.rows) - 1

    def inc(self, reg, k):
        return self.node('+' + str(reg), k)

    def loop(self, reg, k, body):
        header = self.node('pending')
        self.rows[header] = '-' + str(reg), (body(header), k)
        return header

    def transfer(self, a, b, k):
        return self.loop(a, k, lambda h: self.inc(b, h))

    def duplicate(self, a, b, c, k):
        return self.loop(a, k, lambda h: self.inc(b, self.inc(c, h)))

    def pairing(self, a, b, out, k):
        h = self.node('pending')
        test = self.node('-' + str(a), self.transfer(a, b, self.inc(out, h)), k)
        self.rows[h] = '-' + str(b), (self.inc(a, self.inc(out, h)), test)
        return h

    def push(self, k):
        return self.transfer(2, 6, self.pairing(1, 6, 7, self.transfer(7, 2, k)))

    def combine(self, k):
        scaled = self.loop(7, k, lambda h: self.inc(1, self.inc(1, self.inc(1, self.inc(1, h)))))
        done = self.transfer(7, 2, self.pairing(1, 6, 7, scaled))
        return self.loop(2, done, lambda h: self.inc(7, self.node('-6', h, self.transfer(7, 6, h))))

    def symbol(self, c, k):
        if c in 'ABC':
            return self.inc({'A': 4, 'B': 5, 'C': 3}[c], k)
        if c in 'XYZ':
            return self.loop({'X': 4, 'Y': 5, 'Z': 3}[c], k, lambda h: h)
        if c in 'abc':
            reg = {'a': 4, 'b': 5, 'c': 3}[c]
            return self.push(self.duplicate(reg, 6, 1, self.transfer(6, reg, k)))
        for _ in range(int(c) if c.isdigit() else 'imue'.index(c)):
            k = self.inc(1, k)
        return self.push(k) if c.isdigit() else self.combine(k)


@cache
def template(c):
    code = Program()
    return code.symbol(c, -1), code.rows


def match_operator(c, start, opcode=old_opcode):
    entry, rows = template(c)
    todo, seen, returns = [(entry, start)], set(), set()
    while todo:
        p, q = todo.pop()
        if (p, q) in seen:
            continue
        seen.add((p, q))
        if p == -1:
            returns.add(q)
            continue
        op, children = rows[p]
        actual, targets = opcode(q)
        if actual != op:
            return None
        todo.extend(zip(children, targets, strict=True))
    if len(returns) == 1:
        return returns.pop()
    return None


def recover():
    current = '0101100100101100000'
    start = current
    word = ''
    while current != RESUME:
        if len(word) >= 517:
            raise ValueError("Failed to recover the predecessor word within 517 operations")
        # Prefer a longer literal/constructor over the same macro followed by
        # fewer increment instructions. The continuation must be common to all exits.
        for c in 'abc9876543210eumiABCXYZ':
            nxt = match_operator(c, current)
            if nxt is not None:
                word += c
                current = nxt
                break
        else:
            raise ValueError(f'Unrecognized operator at {current}')
    packed = int(re.search(r'packedWord392 : Nat :=\s*(0x[0-9a-f]+)', DATA)[1], 16)
    if word != ''.join(chr((packed >> (7*i)) & 127) for i in range(517)):
        raise ValueError("Recovered predecessor word differs from Lean")
    return start, word


def verify():
    start, old = recover()
    edited = old[:375] + 'abe' + old[378:415] + '44am' + old[45:68] + 'iu' + old[450:]
    if len(edited) != 511:
        raise ValueError("Edited source word does not have 511 operations")
    code = Program()
    entry = RESUME
    for c in reversed(edited):
        entry = code.symbol(c, entry)
    todo, seen, histogram = [(observable(''), 0)], set(), Counter()
    while todo:
        ref, literal = todo.pop()
        if (ref, literal) in seen:
            continue
        seen.add((ref, literal))
        location = entry if ref == start else ref
        tag, targets = code.rows[location] if isinstance(location, int) else old_opcode(location)
        actual, outputs = physical(literal)
        if actual != tag:
            raise ValueError(f"Opcode mismatch at source {ref} and literal {literal}: expected {tag}, got {actual}")
        todo.extend(zip(targets, outputs, strict=True))
        histogram[tag] += 1
    if not (len(seen) == 15608 and histogram['h-1'] == 1):
        raise ValueError("Source/literal comparison has the wrong pair or halt count")
    print(f'{len(old)} source characters, {len(edited)} edited characters, {len(seen)} pairs, one paired halt')


if __name__ == '__main__':
    if len(sys.argv) == 2:
        check_appendix(sys.argv[1])
    verify()
