"""Recover the unary register decoder from the literal blank-tape machine.

Each register instruction has a control word in the 40 tape cells starting
at the root and going left. Work from the actual checkpoint and explore both
branches even when a register value is known at the first visit to a site.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "formalization/ZF159"
DIGEST = "bfec5b87c5c032dc3719e5a656cbe073f411dd2d79c97b58a7c9ab1300a71a16"
GUARD = (0, 1, 1, 1, 1, 1, 1, 0)
WIDTH = 40
BOOT = 42726
ROOT_STATE = 88


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verified_data(name, digest):
    raw = (ROOT / "data" / name).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, f"wrong bytes for {name}")
    return raw


def table():
    raw = verified_data("zf159.tm", DIGEST)
    rows = {}
    for index, line in enumerate(raw.decode("ascii").splitlines()):
        q, b, w, direction, target = line.split()
        key = int(q), int(b)
        require(key == divmod(index, 2), f"out-of-order table row {index}")
        require(w in ("0", "1") and direction in ("L", "R"), f"bad action {line}")
        require(0 <= int(target) <= 159, f"bad target {target}")
        rows[key] = (int(w), 1 if direction == "R" else -1, int(target))
    require(len(rows) == 318, "wrong table size")
    require([k for k,v in rows.items() if v[2] == 159] == [(101, 0)] and
            rows[101, 0] == (0, 1, 159), "wrong terminal transition")
    return rows


def address(bits):
    return sum((1 - v) << i for i, v in enumerate(bits))


def decode(rows, word):
    window = [1 - ((word >> i) & 1) for i in range(WIDTH)] + list(reversed(GUARD))

    def walk(q, h, data):
        for _ in range(168):
            require(-len(GUARD) <= h < WIDTH, f"window exit at {word}")
            action = rows[q, data[h]]
            if action[2] == 159:
                return "halt", None
            data[h], delta, q = action
            h -= delta
            if (q, h) == (ROOT_STATE, 0):
                require(data[WIDTH:][::-1] == list(GUARD), "modified guard")
                return "root", address(data[:WIDTH])
            if h == WIDTH - 1:
                require(data[h] == 1, "missing unary marker")
                return "gate", q
        raise ValueError(f"window timeout at {word}")

    def back(q):
        kind, target = walk(q, WIDTH - 2, window.copy())
        require(kind == "root", "missing return")
        return target

    kind, result = walk(ROOT_STATE, 0, window)
    if kind == "halt":
        return 17, ()
    if kind == "root":
        return 16, (result,)
    if 9 <= result <= 16:
        return result - 9, (back(26),)
    require(18 <= result <= 25, f"bad selector {result}")
    return result - 18 + 8, (back(27), back(26))


def reference():
    raw = verified_data("instructions.json", "cd3f3ece5a09204c582858be8d925f37da6eb9f0a0af58b2d357e84f20c5364d")
    regs = [3, 1, 2, 0, 4, 5, 32, 6, 7]
    old = [(16, args) if op == "jump" else (17, []) if op == "stop" else
           (regs[args[0]] + (8 if op == "sub" else 0), args[1:])
           for op, *args in json.loads(raw)]
    signature = [(8,[2,1]),(7,[0]),(2,[3]),(15,[5,4]),(1,[2]),
                 (10,[7,6]),(7,[5]),(15,[8,3]),(9,[10,9]),(0,[8])]
    starts = [i for i in range(len(old)) if
              [(op, [d-i for d in dest]) for op,dest in old[i:i+10]] == signature]
    require(len(starts) == 70, "shortened push signature changed")
    graph = dict(enumerate(old))
    graph.update({18: (8,[19,21]), 19: (10,[20,19]), 20: (2,[23]), 21: (0,[22]),
                  22: (15,[25,-1]), 23: (14,[25,24]), 24: (2,[2412]),
                  2412: (4,[2413]), 2413: (3,[23])})
    for i in starts:
        graph[i+4] = (0,[i+2])
        graph[i+7] = (15,[i+10,i+3])
        del graph[i+8], graph[i+9]
    return graph


def recover(rows):
    graph = reference()
    pending = [18]
    addresses = {18: 1}
    instructions = {}
    extras = []
    for i in pending:
        op, targets = decode(rows, addresses[i])
        expected, destinations = graph[i]
        require(op == expected and len(targets) == len(destinations),
                f"instruction disagrees at reference label {i}")
        for dest, word in zip(destinations, targets):
            if dest < 0:
                extras.append(word)
            elif dest not in addresses:
                addresses[dest] = word
                pending.append(dest)
            else:
                require(addresses[dest] == word, f"inconsistent window at {dest}")
        instructions[addresses[i]] = op, targets
    require(addresses.keys() == graph.keys() and len(set(addresses.values())) == len(addresses),
            "reference graph is incomplete or has duplicate windows")
    order = sorted(addresses)
    words = [addresses[i] for i in order]
    # Close the graph under the three returns omitted by the paper.
    require(len(extras) == 3, "unexpected number of off-list returns")
    pending = extras
    for word in pending:
        if word not in instructions:
            op, targets = instructions[word] = decode(rows, word)
            words.append(word)
            pending.extend(targets)
            require(len(words) <= 2283, "unexpected number of additional windows")
    require(len(words) == 2283, "unexpected decoder size")
    labels = {word: pc for pc, word in enumerate(words)}
    return [(word, op, tuple(labels[d] for d in targets))
            for word in words for op, targets in [instructions[word]]], dict(
                (old, new) for new, old in enumerate(order))


def literal(rows):
    def action(t):
        if t[2] == 159:
            return ".halt false .right"
        w, delta, q = t
        return f".go {str(bool(w)).lower()} .{'right' if delta == 1 else 'left'} {q}"

    def branch(lo, hi, pad):
        if hi == lo + 1:
            return pad + f"if b then {action(rows[lo, 1])} else {action(rows[lo, 0])}"
        mid = (hi + lo) // 2
        return (pad + f"if q.val < {mid} then\n" + branch(lo, mid, pad + "  ") +
                "\n" + pad + "else\n" + branch(mid, hi, pad + "  "))

    return """module
public import OpenTuring.Machine.Binary.Terminal.Transition

/-! Generated by scripts/generate.py from all 318 entries of data/zf159.tm. -/
@[expose] public section
namespace ZF159
open OpenTuring.Machine.Binary.Terminal

def machine : TM 159 where
  trans q b :=
""" + branch(0, 159, "    ") + "\n\nend ZF159\n"


def paper_table(rows):
    """Print numeric states in four columns using the archived action order."""
    def token(action):
        write, step, target = action
        return f"{write}{'R' if step == 1 else 'L'}{target}"

    lines = [r"\begin{tabular}{rll@{\qquad}rll@{\qquad}rll@{\qquad}rll}",
             " & ".join(["State", "0", "1"] * 4) + r" \\",
             r"\hline"]
    for row in range(40):
        cells = []
        for q in range(row, 159, 40):
            cells.extend([str(q), token(rows[q, 0]), token(rows[q, 1])])
        cells.extend([""] * (12 - len(cells)))
        lines.append(" & ".join(cells) + r" \\")
    lines.append(r"\end{tabular}")
    return "\n".join(lines) + "\n"


def image(graph):
    # Control address, opcode, zero/unique successor and positive successor.
    words = []
    require(len(graph) == 2283, "unexpected image length")
    for pc, (path, op, targets) in enumerate(graph):
        require(0 <= path < 1 << WIDTH, f"bad address at {pc}")
        require(0 <= op <= 17, f"bad opcode at {pc}")
        arity = 0 if op == 17 else 2 if 8 <= op < 16 else 1
        require(len(targets) == arity, f"bad target count at {pc}")
        require(all(0 <= j < len(graph) for j in targets), f"bad target at {pc}")
        row = path | (op << 40)
        for i, target in enumerate(targets):
            row |= target << (45 + 12 * i)
        words.append(row)
    banks = [sum(v << (69 * j) for j, v in enumerate(words[i:i+16]))
             for i in range(0, len(words), 16)]
    return """module

/-! Generated input to the kernel decoder check. Each 69-bit entry carries a
40-bit address, a five-bit operation and two twelve-bit labels. -/
@[expose] public section
namespace ZF159

abbrev PC := Fin 2283
abbrev Reg := Fin 8

def bank : Nat → Nat
""" + "".join(f"  | {i} => 0x{v:x}\n" for i,v in enumerate(banks)) + """  | _ => 0

end ZF159
"""


def startup(rows):
    """Emit proposed checkpoints. Lean independently checks every transition."""
    points = []
    lo = hi = q = head = 0
    ones = set()

    def side(positions):
        bits = sum(1 << i for i, x in enumerate(positions) if x in ones)
        return f"{len(positions)} 0x{bits:x}"

    for n in range(1, BOOT + 1):
        write, delta, q = rows[q, int(head in ones)]
        (ones.add if write else ones.discard)(head)
        head += delta
        lo, hi = min(lo, head), max(hi, head)
        if n % 512 == 0 or n == BOOT:
            left = side(range(head - 1, lo - 1, -1))
            right = side(range(head + 1, hi + 1))
            points.append(f"  | {len(points)+1} => point {q} ({head}) {left} "
                          f"{str(head in ones).lower()} {right}\n")
    require((q, head) == (ROOT_STATE, -8), "unexpected startup endpoint")
    return """module
public import ZF159.Machine.Table
public import OpenTuring.Machine.Binary.Terminal.Zipper
public import OpenTuring.Verification.VerifyInterval

/-! Generated by scripts/generate.py. The tape halves list the nearest bit first. -/
@[expose] public section
namespace ZF159.Startup
open OpenTuring.Machine.Binary.Terminal

def side (length bits : Nat) := (List.range length).map bits.testBit

def point (q : Fin 159) (head : Int) (ll l : Nat) (b : Bool) (rl r : Nat) : ZConfig 159 :=
  ⟨some q, head, ⟨side ll l, b, side rl r⟩⟩

def checkpoint : Nat → ZConfig 159
""" + "".join(points) + """  | _ => .init

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def block (i : Nat) := decide (machine.zsteps 512 (checkpoint i) = checkpoint (i+1))

verify_interval blocks 0 83 1 using block

theorem replay : machine.zsteps 42726 ZConfig.init = checkpoint 84 := by
  have run : ∀ i : Nat, i ≤ 83 → machine.zsteps (512*i) ZConfig.init = checkpoint i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [Nat.mul_succ, TM.zsteps_add, ih (Nat.le_of_succ_le hi)]
      exact of_decide_eq_true (blocks i (Nat.zero_le i) hi)
  have tail : machine.zsteps 230 (checkpoint 83) = checkpoint 84 := by decide +kernel
  rw [show 42726 = 512*83 + 230 by rfl, TM.zsteps_add, run 83 (by decide), tail]

end ZF159.Startup
"""


def statement(rows):
    """Give Comparator a linear table with no project dependencies."""
    # Keep run in terms of Nat.repeat. In the single-file Challenge, a recursive
    # match on Nat would also supply the matcher for Membership.lift. Compiling
    # those modules separately in Solution gives that helper a different name.
    def cell(action):
        if action[2] == 159:
            return "(false, 1, none)"
        write, delta, q = action
        return f"({str(bool(write)).lower()}, {delta}, some {q})"

    entries = [f"    ({cell(rows[q, 0])}, {cell(rows[q, 1])})" for q in range(159)]
    return """module

/-! Generated from data/zf159.tm. Each pair lists the zero and one transitions.
The absent instruction enters the terminal state. -/
@[expose] public section
namespace ZF159.Literal

abbrev Action := Bool × Int × Option (Fin 159)

def rows : List (Action × Action) := [
""" + ",\n".join(entries) + """]

def lookup (q : Fin 159) (b : Bool) : Action :=
  let row := rows[q.val]'(show q.val < 159 from q.isLt)
  if b then row.2 else row.1

abbrev Configuration := Option (Fin 159) × Int × (Int → Bool)

def tick (s : Configuration) : Configuration :=
  match s.1 with
  | none => s
  | some q =>
    let x := s.2.1
    let tape := s.2.2
    let action := lookup q (tape x)
    (action.2.2, x + action.2.1, fun i => if i = x then action.1 else tape i)

def run (n : Nat) : Configuration :=
  Nat.repeat tick n (some 0, 0, fun _ => false)

end ZF159.Literal
"""


def challenge_source(literal):
    """Inline the definitions shared with Solution so Challenge needs only Std."""
    library = ROOT.parent / "OpenTuring"
    sources = [
        library / (name + ".lean") for name in (
            "Logic/AxiomSet", "Logic/Membership", "Logic/Membership/Equality",
            "SetTheory/Axioms", "Theory/ZF/Axioms", "Machine/Binary/Transition",
            "SetTheory/Arithmetic/Internal", "Logic/History", "SetTheory/BinaryHistory/Basic",
        )
    ]
    parts = ["module\npublic import Std\n\n@[expose] public section", literal.split("@[expose] public section")[1].strip()]
    # Preserve file-local opens and variables when combining the modules.
    for path in [*sources, SOURCE / "Statement.lean"]:
        text = path.read_text()
        header, body = text.split("@[expose] public section", 1)
        opens = [line for line in header.splitlines() if line.startswith("open ")]
        body = "\n".join([*opens, body.strip()])
        parts.append(f"-- {path.relative_to(ROOT.parent)}\nsection\n{body}\nend")
    parts.append("""open ZF159.Literal in
theorem ZF159.startup_control : (run 42726).1 = some 88 ∧ (run 42726).2.1 = -8 := by
  sorry

theorem ZF159.blank_tape_nonhalting (n : Nat) : (ZF159.Literal.run n).1 ≠ none := by
  sorry

open OpenTuring.Logic.Membership OpenTuring.Theory.ZF in
theorem ZF159.independent :
    ∃ H, ZF159.RepresentsHalting H ∧ ¬ Provable H ∧ ¬ Provable (Neg H) := by
  sorry
""")
    return "\n\n".join(parts)


def check_claims(challenge):
    """Catch a missing comparison or audit before starting the Lean build."""
    project = SOURCE.parent
    config = json.loads((project / "comparator.json").read_text())
    claims = re.findall(r"^theorem (ZF159\.\w+)\b", challenge, re.MULTILINE)
    require(claims and sorted(config["theorem_names"]) == sorted(claims),
            "Comparator must check every Challenge theorem exactly once")
    audit = (project / "Audit.lean").read_text()
    audited = set(re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE))
    missing = set(claims) - audited
    require(not missing, f"missing axiom audits: {sorted(missing)}")


def check_word():
    reference_word = verified_data(
        "word.txt", "3c047b3f6ac74b1ded7254247102256d3121a318dac59a5a1808b00b580c0773"
    ).decode("ascii").strip()
    emitter = (SOURCE / "Execution/Emission.lean").read_text()
    word = "".join(re.findall(r'opword\s+"([aAdDhHIP+]+)"', emitter))
    require(word + "XY" == reference_word, "formula-emission spelling differs from the archive")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check_word()
    rows = table()
    graph, _ = recover(rows)
    machine = SOURCE / "Machine"
    runner = statement(rows)
    challenge = challenge_source(runner)
    check_claims(challenge)
    outputs = {
        machine / "Table.lean": literal(rows),
        machine / "Image.lean": image(graph),
        machine / "Startup.lean": startup(rows),
        SOURCE / "Literal.lean": runner,
        SOURCE.parent / "Challenge.lean": challenge,
        ROOT / "paper/machine-table.tex": paper_table(rows),
    }
    for path, source in outputs.items():
        if args.write:
            if not path.exists() or path.read_text() != source:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
        else:
            require(path.read_text() == source, f"out of date: {path}")
    print(f"Verified {len(rows)} table cells and {len(graph)} decoder addresses.")


if __name__ == "__main__":
    main()
