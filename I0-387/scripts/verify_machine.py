#!/usr/bin/env python3
"""Independently parse the literal, check graph reachability, and replay startup."""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "data" / "I0-387.tm"
PROJECT = ROOT / "formalization"
PAPER = ROOT / "paper" / "i0-387.tex"
EXPECTED = "4ec49e6e7157f9e463fba6672cbe2f4df908d25a32e93d29f1deffbf6b8ca0bf"


def validate():
    raw = SOURCE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == EXPECTED
    header, *lines = raw.decode("ascii").splitlines()
    assert header == "#! start 0"
    table = {}
    literal = 0
    for line in lines:
        q, read, write, direction, target = line.split()
        q, read, write, target = map(int, (q, read, write, target))
        assert 0 <= q < 387 and 0 <= target <= 387
        assert read in (0, 1) and write in (0, 1) and direction in ("L", "R")
        assert (q, read) not in table
        table[q, read] = (write, direction, target)
        code = 1 + 4 * target + 2 * (direction == "R") + write
        literal |= code << (11 * (2 * q + read))
    assert len(table) == 774
    machine_source = PROJECT / "I0_387" / "Machine.lean"
    for path in [machine_source, PROJECT / "Challenge.lean"]:
        match = re.search(r"^def machine : I0451\.Table :=\s*(0x[\da-f]+)$",
                          path.read_text(), re.MULTILINE)
        assert match and int(match.group(1), 16) == literal, f"{path.name} differs from the literal table"
    assert re.search(r"^def offsetMachine : OpenTuring\.Machine\.Offset\.Table \.standard :=\s*⟨machine⟩$",
                     machine_source.read_text(), re.MULTILINE), "Offset table must wrap the published raw machine"
    for path in [PROJECT / "I0_387" / "Compatibility" / "Machine.lean", PROJECT / "Challenge.lean"]:
        assert re.search(r"^def blankHalts : Prop := I0451\.Halts machine blank$",
                         path.read_text(), re.MULTILINE), f"{path} changes the published halting predicate"
    appendix = re.findall(
        r"\\MachineState\{(\d+)\}\{([01])\}\{([LR])\}\{(\d+)\}"
        r"\{([01])\}\{([LR])\}\{(\d+)\}", PAPER.read_text()
    )
    assert len(appendix) == 387
    printed = {}
    for q, write0, direction0, target0, write1, direction1, target1 in appendix:
        printed[int(q), 0] = (int(write0), direction0, int(target0))
        printed[int(q), 1] = (int(write1), direction1, int(target1))
    assert printed == table, "Paper appendix differs from the literal table"
    seen = {0}
    work = [0]
    while work:
        q = work.pop()
        for b in (0, 1):
            target = table[q, b][2]
            if target != 387 and target not in seen:
                work.append(target)
                seen.add(target)
    assert len(seen) == 387
    q = head = 0
    ones = set()
    for _ in range(15152):
        write, direction, q = table[q, int(head in ones)]
        (ones.add if write else ones.discard)(head)
        head += 1 if direction == "R" else -1
    left = sum(1 << (head - 1 - p) for p in ones if p < head)
    right = sum(1 << (p - head) for p in ones if p >= head)
    assert (q, head, left, right) == (202, 10, 2, 0x7f5fdaab9fffffffffffffd3)
    print("Lean literals and paper appendix match all 774 rows. Graph reaches all 387 working states.")
    print(f"After 15152 transitions: state={q}, head={head}, left={left:#x}, right={right:#x}.")


if __name__ == "__main__":
    validate()
