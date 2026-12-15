#!/usr/bin/env python3
"""Recover the observable register program from the literal I0-387 machine.

A logical address is an integer with its first bit in position zero. Its
complement is the physical prefix. This implementation stops a selector when
it reaches offset 61, after consuming all known prefix zeros. All arithmetic
continues through the uniform register lemmas of UnaryRegister.lean.
"""
from collections import Counter, deque
from functools import cache
from pathlib import Path
import sys

WIDTH, LEFT, ROOT = 61, -14, 202
PREFIX_MASK = (1 << WIDTH) - 1
LEFT_MARKER = 1 << (-2 - LEFT)
GUARD_MASK = (1 << -LEFT) - 1
SLOTS = [4, 1, 2, 3, 5, 7, 0, 6, 8]
INC = [48, 67, 78, 73, 99, 84, 63, 39, 51]
DEC = [56, 40, 29, 16, 62, 52, 72, 49, 54]
ROWS = {}
for line in (Path(__file__).resolve().parents[1] / 'data/I0-387.tm').read_text().splitlines()[1:]:
    q, b, w, d, t = line.split()
    ROWS[int(q), int(b)] = (int(w), 1 if d == 'R' else -1, int(t))


def walk(state, head, tape, depart=False):
    for step in range(202):
        if not (depart and step == 0) and (state in (ROOT, 387) or head == WIDTH):
            return state, head, tape
        if not LEFT <= head < WIDTH:
            raise ValueError(f"Decoder state {state} moved the head outside the window: {head}")
        b = (tape >> (head - LEFT)) & 1
        if (state, b) in ((182, 1), (112, 1)):
            raise ValueError("Reassigned startup arm used at runtime")
        w, d, state = ROWS[state, b]
        tape ^= (w ^ b) << (head - LEFT)
        head += d
    raise ValueError('Window walk did not reach its interface')


def address(state, head, tape):
    if not (state == ROOT and head == 0 and tape & GUARD_MASK == LEFT_MARKER):
        raise ValueError("Decoder input did not reach the reference window origin")
    return (tape >> -LEFT) ^ PREFIX_MASK


@cache
def dispatch(a):
    if not 0 <= a <= PREFIX_MASK:
        raise ValueError(f"Decoder address does not fit the {WIDTH}-cell window: {a}")
    tape = ((PREFIX_MASK ^ a) << -LEFT) | LEFT_MARKER
    q, h, tape = walk(ROOT, 0, tape, depart=True)
    if q == 387:
        return 'h-1', ()
    if q == ROOT:
        return 'pure', (address(q, h, tape),)
    if not (h == WIDTH and (tape >> (WIDTH-1-LEFT)) & 1):
        raise ValueError("Decoder did not stop at the window end with the marker intact")
    positive = address(*walk(147, WIDTH - 1, tape))
    if q in INC:
        return '+' + str(SLOTS[INC.index(q)]), (positive,)
    if q not in DEC:
        raise ValueError(f"Unknown decrement state {q}")
    zero = address(*walk(109, WIDTH - 1, tape))
    return '-' + str(SLOTS[DEC.index(q)]), (positive, zero)


@cache
def observable_address(a):
    for _ in range(7):
        tag, succ = dispatch(a)
        if tag != 'pure':
            return a
        a, = succ
    raise ValueError('More than six successive silent returns')


def opcode(a):
    return dispatch(observable_address(a))


def verify_mapping(lines):
    """Replay each Lean source row and both branches against the literal decoder."""
    rows = []
    for line in lines:
        index, source, address, operation, *edges = line.split()
        if int(index) != len(rows):
            raise ValueError(f"Decoder map expected row index {len(rows)}, got {index}")
        rows.append((int(source), int(address), operation, tuple(map(int, edges))))
    if len(rows) != 15103 or len({source for source, *_ in rows}) != 15103:
        raise ValueError("Decoder map must contain 15,103 distinct source addresses")
    if not (rows[0][:2] == (1, 0) and any(row[:2] == (77, 44) for row in rows)):
        raise ValueError("Decoder map is missing the root or startup-edge witness")

    counts = Counter()
    for source, address, operation, edges in rows:
        actual, outputs = opcode(address)
        if actual != operation:
            raise ValueError(f"Map row {source} at {address}: expected {operation}, got {actual}")
        counts[operation[0]] += 1
        for target, index, physical in zip(edges[::2], edges[1::2], outputs, strict=True):
            if not (0 <= index < len(rows) and rows[index][0] == target):
                raise ValueError(f"Map row {source}: expected target {target} at index {index}")
            if observable_address(physical) != observable_address(rows[index][1]):
                raise ValueError(f"Map row {source}: physical edge does not lead to target {target}")
    if counts != Counter({'+': 8040, '-': 7062, 'h': 1}):
        raise ValueError(f"Unexpected opcode totals in the mapped decoder: {counts}")
    print(f"{len(rows)} source labels, {counts['+'] + 2*counts['-']} mapped edges")


def verify():
    work = deque([0])
    seen = {0}
    graph = {}
    kinds = Counter()
    while work:
        a = work.popleft()
        tag, succ = graph[a] = dispatch(a)
        kinds[tag[0]] += 1
        for b in succ:
            if b not in seen:
                seen.add(b)
                work.append(b)
    if not (len(seen) == 15609 and max(a.bit_length() for a in seen) == 45):
        raise ValueError("Observable decoder has the wrong address count or maximum address width")
    if kinds != Counter({'+': 8039, '-': 5627, 'p': 1942, 'h': 1}):
        raise ValueError(f"Unexpected opcode totals in the observable decoder: {kinds}")
    # Repeated signature refinement produces the coarsest observable partition.
    color = {a: 0 for a in graph}
    count = 1
    while True:
        classes = {}
        new = {}
        for a in graph:
            tag, succ = opcode(a)
            key = tag, tuple(color[b] for b in succ)
            new[a] = classes.setdefault(key, len(classes))
        if count == len(classes):
            break
        color, count = new, len(classes)
    if count != 12880:
        raise ValueError(f"Expected 12,880 predecessor rows, found {count}")
    a = 0
    regs = [0] * 9
    for _ in range(557):
        tag, succ = opcode(a)
        i = int(tag[1:])
        if tag[0] == '+':
            regs[i] += 1
            a = succ[0]
        elif regs[i]:
            regs[i] -= 1
            a = succ[0]
        else:
            a = succ[1]
    # Logical address 001101 is written in reader order (least significant first).
    if not (a == 44 and regs == [6, 0, 0, 0, 2, 0, 0, 1, 6]):
        raise ValueError(f"Startup replay reached the wrong address or registers: {a}, {regs}")
    print('15609 boundary addresses, maximum length 45, 12880 observable classes, one halt.')
    print('8039 increment, 5627 decrement and 1942 pure dispatches.')
    print('557 observable operations reach address 44 with logical registers', regs)


if __name__ == '__main__':
    if sys.argv[1:] == ['--mapped-rows']:
        verify_mapping(sys.stdin)
    elif len(sys.argv) == 1:
        verify()
    else:
        sys.exit('usage: verify_decoder.py [--mapped-rows]')
