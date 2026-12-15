"""Independent readback of the entire blank-tape configurations in the note.

No imports from the constructor, window decoder or register verifier.
"""
from pathlib import Path

# Adapted from the pinned archive's blank.py. See data/LICENSE.txt.
N = 159
TABLE = Path(__file__).resolve().parents[1] / "data" / "zf159.tm"
HALT = (101, 0, 0, "R", 159)


class ReplayMismatch(ValueError):
    """The literal machine did not match a frozen startup checkpoint."""


def read_machine():
    table = {}
    for row in TABLE.read_text("ascii").splitlines():
        state, read, write, direction, target = row.split()
        table[int(state), int(read)] = int(write), direction, int(target)
    if set(table) != {(q, b) for q in range(N) for b in range(2)}:
        raise ValueError("ZF159 table must cover both actions of every working state")
    if [k + v for k, v in table.items() if v[-1] == N] != [HALT]:
        raise ValueError("ZF159 table has a different halting transition")
    return table


def support(window, left, pad, values):
    unary = '1' * pad + '00' + ''.join('1' * (v + 1) + '0' for v in values)
    return ({left + i for i, c in enumerate(window) if c == '1'} |
            {left - 1 - i for i, c in enumerate(unary) if c == '1'})


def snapshots():
    control = format(0x7e7fffffffff, '048b')[::-1]
    for t, pad, values in [(11960, 19, [9, 0, 3, 0, 0, 0, 0, 0]),
                           (31584, 74, [3, 0, 0, 0, 0, 0, 0, 0]),
                           (42726, 91, [0, 0, 0, 0, 0, 0, 2, 0])]:
        yield t, 88, -8, support(control, -47, pad, values)


def replay(table):
    ones = set()
    elapsed = state = x = 0
    for t, q, position, wanted in snapshots():
        while elapsed < t:
            w, d, state = table[state, int(x in ones)]
            (ones.add if w else ones.discard)(x)
            x += 1 if d == 'R' else -1
            elapsed += 1
            if state == N:
                raise ReplayMismatch(f"ZF159 halted before checkpoint {elapsed}")
        if not (state == q and x == position and ones == wanted):
            raise ReplayMismatch(
                f"ZF159 checkpoint {elapsed} mismatch: state={state}, head={x}, "
                f"tape delta={sorted(ones ^ wanted)[:10]}"
            )
        print('Verified full tape at step', t, 'state', q, 'head', position, 'ones', len(ones))


if __name__ == '__main__':
    table = read_machine()
    replay(table)
    changed = table.copy()
    w, d, j = changed[0, 0]
    changed[0, 0] = (1 - w, d, j)
    try:
        replay(changed)
    except ReplayMismatch:
        print('Rejected a changed initial write')
    else:
        raise AssertionError('Mutation reached the same checkpoints')
