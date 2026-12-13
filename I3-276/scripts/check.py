"""Verify or regenerate the checked inputs to the I3-276 Lean proof."""

import argparse
from collections import deque
import hashlib
from itertools import takewhile
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "formalization"
TABLE = ROOT / "data/i3-276.tm"
GRAPH = ROOT / "data/source.json"
PAPER = ROOT / "paper/i3-276.tex"
LITERAL = SOURCES / "I3_276/Literal.lean"
CHALLENGE = SOURCES / "Challenge.lean"
COMPATIBILITY_STATEMENT = SOURCES / "I3_276/Compatibility/Statement.lean"
DECODER = SOURCES / "I3_276/Machine/DecoderTable.lean"
SHA256 = "fcf17b455fb6519203d210b02cb38a99b662dcdf73b73e59be767e503133b663"
THEORY_SHA256 = "b8ed11d08c6e54f2f6487b7189914936b25e5b9757adfb9f109e0b303228db3f"
REGISTER_COUNT = 11
FANOUT = 4


# Literal machine and standalone statement

def packed_action(write, direction, target):
    return 4 * int(target) + 2 * int(write) + (direction == "R")


def read_machine_rows():
    data = TABLE.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("input differs from the supplied i3-276.tm")
    header, *lines = data.decode("ascii").splitlines()
    if header != "#! start 0" or len(lines) != 552:
        raise ValueError("unexpected header or row count")
    out = []
    for i, line in enumerate(lines):
        q, read, write, direction, target = line.split()
        if (int(q), int(read)) != divmod(i, 2):
            raise ValueError(f"row {i} is missing or out of order")
        if write not in ("0", "1") or direction not in ("L", "R") or not 0 <= int(target) <= 276:
            raise ValueError(f"invalid action at row {i}")
        out.append(packed_action(write, direction, target))
    return out


def check_paper_table(rows):
    entries = re.findall(
        r"\\MachineState\{(\d+)\}\{([01])\}\{([LR])\}\{(\d+)\}"
        r"\{([01])\}\{([LR])\}\{(\d+)\}",
        PAPER.read_text(encoding="utf-8"),
    )
    appendix = {
        int(q): (packed_action(w0, d0, t0), packed_action(w1, d1, t1))
        for q, w0, d0, t0, w1, d1, t1 in entries
    }
    expected = {q: (rows[2*q], rows[2*q + 1]) for q in range(len(rows) // 2)}
    if len(entries) != len(expected) or appendix != expected:
        raise SystemExit("The paper's transition table differs from data/i3-276.tm")
    print(f"Matched all {len(rows)} transition rows in the paper appendix.")


def render_literal(rows, *, frozen=False):
    groups = [", ".join(map(str, rows[i:i + 12])) for i in range(0, len(rows), 12)]
    array = ",\n  ".join(groups)
    packed = sum(row << (11 * i) for i, row in enumerate(rows))
    if frozen:
        machine = "def machine : PalomarI3380.Machine := ⟨276, packedLiteral⟩"
    else:
        machine = (
            "def machine : OpenTuring.Machine.Packed.StandardMachine :=\n"
            "  OpenTuring.Machine.Packed.Machine.ofLiteral "
            "(format := .standard) (workingStates := 276) packedLiteral"
        )
    return f"""module
public import OpenTuring.Machine.Packed
@[expose] public section

namespace I3_276.Shared

/-- All 552 actions in the supplied file. Regenerate with python3 scripts/check.py --write literal. -/
def literal : Array Nat := #[
  {array}
]

def packedLiteral : Nat := {hex(packed)}

{machine}

end I3_276.Shared
"""


def render_compatibility_statement(theory, literal, statement):
    namespace = "namespace I3_276"

    def frozen_chunk(source):
        # Keep the original statement predicate in the standalone snapshot.
        # Compatibility/Machine proves its equivalence to the generic live runner.
        source = source.replace(
            "open OpenTuring.Machine.Packed (blank)",
            "open OpenTuring.Machine.Packed (HaltsFrom blank)")
        source = source.replace(
            "OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank",
            "HaltsFrom machine blank")
        return (source.split(namespace + ".Shared", 1)[1]
                .replace("end I3_276.Shared", "end I3_276")
                .replace("OpenTuring.Machine.Packed", "PalomarI3380")
                .replace("OpenTuring.Theory.ZF.Axiom", "PalomarI3380.Logic.Axiom")
                .replace("OpenTuring.Logic.Membership.choiceAxiom", "PalomarI3380.Logic.choiceAxiom")
                .replace("OpenTuring.Theory.I3.ArithmeticSigma1Sound.{0}",
                         "PalomarI3380.Logic.ArithmeticSigma1Sound")
                .replace("OpenTuring.Theory.I3.", "PalomarI3380.Logic.")
                .replace("\nopen OpenTuring.SetTheory.Arithmetic\n", "\n")
                .replace("OpenTuring.Logic.FirstOrder", "PalomarI3380.Logic")
                .replace("python3 scripts/check.py", "python3 check.py"))

    return theory + namespace + frozen_chunk(literal) + "\n" + namespace + frozen_chunk(statement)


def render_challenge(statement):
    return statement + """
namespace I3_276

open PalomarI3380 (HaltsFrom blank)
open PalomarI3380.Logic

theorem nonhalting_iff_consistency : (¬ HaltsFrom machine blank) ↔ Theory.Consistent := by
  sorry

theorem exactClaim : IndependenceChallenge := by
  sorry

end I3_276
"""



# Concrete register graph recovery

def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run_instruction(actions, address, registers):
    """Build a width-100 frame with the head at zero and run up to the next root."""
    register_file = "".join("0" + "1" * (r + 1) for r in reversed(registers))
    tape = "1111101" + address.ljust(100, "1") + "0" + register_file
    marks = {i - 7 for i, ch in enumerate(tape) if ch == "1"}
    state, head = 78, 0
    for _ in range(2000):
        write, direction, state = actions[2 * state + (head in marks)]
        (marks.add if write else marks.discard)(head)
        head += direction
        if state == 276:
            return None
        if state != 78:
            continue
        require(head == 0, f"shifted root for {address}")
        word = "".join("1" if i in marks else "0" for i in range(max(marks) + 1))
        pieces = word.rsplit("0", REGISTER_COUNT)
        control, blocks = pieces[0], pieces[1:]
        require(control.endswith("0") and len(blocks) == REGISTER_COUNT, "bad frame")
        require(all(block and set(block) == {"1"} for block in blocks), "bad register file")
        target = control[:-1].rstrip("1")
        require(len(control) - len(target) >= 10, "short output padding")
        values = tuple(len(block) - 1 for block in reversed(blocks))
        return target, tuple(b - a for a, b in zip(registers, values))
    raise ValueError(f"instruction exceeded step bound at {address}")


def identify_instruction(actions, address):
    zeros = (0,) * REGISTER_COUNT
    zero = run_instruction(actions, address, zeros)
    nonzero = run_instruction(actions, address, (1,) * REGISTER_COUNT)
    if zero is None:
        require(nonzero is None, "conditional halt")
        return ["H"]
    require(nonzero is not None, "conditional halt")
    written = [(i, d) for i, d in enumerate(nonzero[1]) if d]
    if not written:
        require(zero == nonzero, "conditional jump")
        return ["J", zero[0]]
    require(len(written) == 1, "multiple register updates")
    reg, delta = written[0]
    if delta == 1:
        require(zero == nonzero, "conditional increment")
        return ["I", reg, nonzero[0]]
    require(delta == -1 and zero[1] == zeros, "unexpected register change")
    return ["D", reg, nonzero[0], zero[0]]


def recover_graph(rows):
    """Enumerate the candidate instructions reachable from the scheduler root."""
    actions = [(row // 2 % 2, 1 if row % 2 else -1, row // 4) for row in rows]
    graph = {}
    pending = deque([""])  # Root of the all-zero register scheduler.
    while pending:
        pc = pending.popleft()
        if pc in graph:
            continue
        graph[pc] = row = identify_instruction(actions, pc)
        pending.extend(row[2:] if row[0] in ("I", "D") else row[1:])
    return graph



# Packed Lean decoder directory

def intern(dictionary, item):
    if item not in dictionary:
        dictionary[item] = len(dictionary)
    return dictionary[item]


def fragment(word):
    """Six length bits followed by tape-order digits (nearest bit is least significant)."""
    if len(word) >= 64:
        raise ValueError("address exceeds fragment width")
    return int(word[::-1] or "0", 2) * 64 + len(word)


def opcode(row, rank, slot):
    tag, *args = row
    register = args.pop(0) if tag in ("I", "D") else 0
    value = "HJID".index(tag) + 4 * register
    for branch, destination in enumerate(args):
        offset = rank[destination] - slot
        field = 2 * abs(offset) + int(offset < 0)
        if field >= 2**16:
            raise ValueError("relative branch exceeds operand width")
        value += field << (6 + 16 * branch)
    return value


def factor_pages(entries):
    """Remove the longest prefix common to each group and intern its children."""
    fragments, pages, parents = {}, {}, []
    for start in range(0, len(entries), FANOUT):
        group = entries[start:start + FANOUT]
        words = [word for word, _ in group]
        first, last = min(words), max(words)
        matching = takewhile(lambda pair: pair[0] == pair[1], zip(first, last))
        prefix = "".join(bit for bit, _ in matching)
        page = tuple((intern(fragments, fragment(word[len(prefix):])), index)
                     for word, index in group)
        parents.append((prefix, intern(pages, page)))
    column = []
    for page in pages:
        for bits, index in page:
            if index >= 512:
                raise ValueError("child exceeds nine-bit index")
            column.append(512 * bits + index)
        column.extend([0] * (FANOUT - len(page)))
    return parents, list(fragments), column


def render_decoder_column(name, entries):
    width = (max(entries).bit_length() + 3) // 4 * 4
    block_size = 128
    blocks = ["0x" + "".join(f"{n:0{width//4}x}" for n in reversed(entries[i:i + block_size]))
              for i in range(0, len(entries), block_size)]

    def select(low, high, indent):
        if high - low == 1:
            return blocks[low]
        middle = (low + high) // 2
        child = indent + "  "
        left = select(low, middle, child)
        right = select(middle, high, child)
        if high - low == 2:
            return f"bif Nat.ble index {low} then {left} else {right}"
        return f"bif Nat.ble index {middle - 1} then\n{child}{left}\n{indent}else\n{child}{right}"

    return (f"def {name} (i : Nat) : Nat :=\n"
            f"  let index := i / {block_size}\n"
            f"  let block := bif Nat.ble index {len(blocks) - 1} then\n"
            f"    {select(0, len(blocks), '    ')}\n  else 0\n"
            f"  (block >>> ({width} * (i % {block_size}))) % {2**width}\n\n")


DECODER_HEADER = """module
@[expose] public section

namespace I3_276.VM.Decoder

/- The lexicographic address sequence is a radix-four directory. Each edge
stores only the new address bits below the longest common prefix of its
children. Equal four-entry pages and equal opcode patterns are shared.
The instruction pattern stores its two *relative* target offsets. -/
"""


def render_decoder(graph):
    pcs = sorted(graph)
    rank = {pc: slot for slot, pc in enumerate(pcs)}
    ops = {}
    entries = [(pc, intern(ops, opcode(graph[pc], rank, slot))) for slot, pc in enumerate(pcs)]
    parents, leaf_bits, leaves = factor_pages(entries)
    tops, inner_bits, inner = factor_pages(parents)
    if any(page >= 1024 for _, page in tops):
        raise ValueError("root exceeds ten-bit index")
    roots = [1024 * fragment(prefix) + page for prefix, page in tops]
    columns = [("pageRoot", roots), ("innerEdge", inner), ("leafEdge", leaves),
               ("innerBits", inner_bits), ("leafBits", leaf_bits), ("operation", list(ops))]
    return (DECODER_HEADER + "".join(render_decoder_column(name, data) for name, data in columns) +
            f"def count : Nat := {len(pcs)}\n\nend I3_276.VM.Decoder\n")



# Command line

def check_generated(path, text, target, write):
    expected = text.encode("utf-8")
    if write:
        path.write_bytes(expected)
    elif not path.is_file() or path.read_bytes() != expected:
        relative = path.relative_to(ROOT)
        raise SystemExit(f"{relative} is missing or out of date. Run python3 scripts/check.py --write {target}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", choices=("literal", "challenge", "decoder", "all"),
                      help="regenerate the selected Lean inputs")
    mode.add_argument("--recover-graph", action="store_true",
                      help="reconstruct the register graph and report the address count")
    args = parser.parse_args()
    target = args.write
    write = target is not None
    rows = read_machine_rows()
    if args.recover_graph:
        print(f"Recovered {len(recover_graph(rows)):,} physical instruction addresses from the transition table.")
        return

    if target in (None, "literal", "all"):
        check_generated(LITERAL, render_literal(rows), "literal", write)
        print(f"Matched all {len(rows)} actions, blank start state 0, SHA-256 {SHA256}")
    if not write:
        check_paper_table(rows)
    if target in (None, "challenge", "all"):
        theory = CHALLENGE.read_bytes().split(b"namespace I3_276\n", 1)[0]
        if hashlib.sha256(theory).hexdigest() != THEORY_SHA256:
            raise SystemExit("The standalone Challenge theory differs from the original statement.")
        statement = render_compatibility_statement(
            theory.decode("utf-8"),
            render_literal(rows, frozen=True),
            (SOURCES / "I3_276/Statement.lean").read_text(encoding="utf-8"),
        )
        check_generated(COMPATIBILITY_STATEMENT, statement, "challenge", write)
        check_generated(CHALLENGE, render_challenge(statement), "challenge", write)
        print("Standalone I3-276 Challenge matches the canonical definitions and table.")
    if target in (None, "decoder", "all"):
        graph = recover_graph(rows)
        if graph != json.loads(GRAPH.read_text(encoding="utf-8")):
            raise SystemExit("Recovered decoder graph differs from data/source.json")
        check_generated(DECODER, render_decoder(graph), "decoder", write)
        print(f"Verified {DECODER.name} against the recovered machine graph.")


if __name__ == "__main__":
    main()
