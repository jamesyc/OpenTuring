"""Check the physical controller against the assembled postfix register program.

Emit bounded Lean data for kernel replay. Neither this script nor its report
substitutes for the unbounded simulation proof.
"""
from collections import deque
import argparse
import json

from .assembly import HALT, S, R, C, assemble


def supports(program):
    support, todo = {2011: {S, R, C}}, [2011]
    while todo:
        pc = todo.pop()
        instruction = program[pc]
        if instruction is None:
            continue
        for branch, target in enumerate(instruction.targets):
            r = instruction.register
            if instruction.operation == "-" and branch == 0 and r not in support[pc]:
                continue
            post = support[pc] | {r} if instruction.operation == "+" else (
                support[pc] - {r} if branch else support[pc])
            if target not in support or not post <= support[target]:
                support[target] = support.get(target, set()) | post
                todo.append(target)
    return support


def window(address):
    return [int(c) for c in f"{(1 << 40) - 1 - address:040b}1000101011"]


def address(cells):
    if cells[40:] != window(0)[40:]:
        raise ValueError("Changed controller guard")
    return sum((1 - b) << (39 - j) for j, b in enumerate(cells[:40]))


def mask(registers):
    return sum(1 << r for r in registers)


def certify(table, program, terminal):
    support = supports(program)
    todo = deque([(127, 39, 598, 2011, {S, R, C}, None)])
    issued, routes, segments = {}, [], []
    while todo:
        state, head, start_address, pc, post, predecessor = todo.popleft()
        if not post <= support[pc]:
            raise ValueError("Support propagation error")
        route = dict(predecessor=predecessor, target=pc, support=mask(post), segments=[])
        cells = window(start_address)
        seen = set()
        while True:
            key = (state, head, address(cells))
            if key in seen:
                raise ValueError(f"Cyclic forced-zero controller route entering label {pc}: {key}")
            seen.add(key)
            segment = dict(state=state, head=head, address=key[2])
            count = 0
            while state != terminal and head != -1:
                if not 0 <= head < 50 or count >= 2000:
                    raise ValueError("Controller window escaped")
                cells[head], motion, state = table[state, cells[head]]
                head += 1 if motion == "R" else -1
                count += 1
            segment.update(duration=count, target=state, result=address(cells))
            if count == 0:
                raise ValueError("Empty controller segment")
            route["segments"].append(len(segments))
            segments.append(segment)
            if state == terminal:
                if pc != HALT:
                    raise ValueError("Unexpected physical halt")
                break
            if cells[0] != 1 or not (8 <= state <= 15 or 17 <= state <= 24):
                raise ValueError("Invalid selector exit")
            operation = "+" if state <= 15 else "-"
            register = state - (8 if operation == "+" else 17)
            instruction = program[pc]
            if instruction is None or (instruction.operation, instruction.register) != (operation, register):
                if operation != "-" or register in post:
                    raise ValueError("Unjustified inserted decrement")
                segment["forced_zero"] = register
                state, head = 26, 0
                continue
            identity = (state, address(cells))
            if pc in issued:
                if issued[pc] != identity:
                    raise ValueError("Multiple issued windows at one logical site")
                break
            issued[pc] = identity
            for branch, target in enumerate(instruction.targets):
                if operation == "-" and branch == 0 and register not in support[pc]:
                    continue
                after = support[pc] | {register} if operation == "+" else (
                    support[pc] - {register} if branch else support[pc])
                todo.append((25 + branch, 0, address(cells), target, after, [pc, branch]))
            break
        routes.append(route)
    if set(issued) | {HALT} != set(program):
        raise ValueError("Incomplete controller closure")
    return support, issued, routes, segments


def lookup_tree(name, element_type, values):
    """Emit low-bit lookup trees with bounded-size definition bodies.

    Bounded callers only select actual rows: splitting a length-n table by
    parity gives exactly the ranges of i // 2 for i < n in each branch.
    """
    values = list(values)
    if not values:
        raise ValueError("Empty lookup table")
    definitions = []

    def emit(items, key):
        if all(item == items[0] for item in items):
            return f".leaf ({items[0]})"
        even, odd = items[::2], items[1::2]
        expression = f".branch ({emit(even, key + 'e')}) ({emit(odd, key + 'o')})"
        if len(items) <= 32:
            return expression
        node = name + "_" + key
        definitions.append(f"def {node} : OpenTuring.Encoding.LookupTree ({element_type}) :=\n  {expression}\n")
        return node

    root = emit(values, "root")
    definitions.append(f"def {name} : OpenTuring.Encoding.LookupTree ({element_type}) := {root}\n")
    return "\n" + "\n".join(definitions)


def indexed_source(count, chunks):
    """Generate the exact tree, with one entry per checked chunk.

    The proof in Indexed uses the ordered traversal, not only the leaf
    invariants. A different permutation of checked chunks must fail.
    """
    source = """module

public import @machine@.Controller.Checked
public import OpenTuring.Encoding.LookupTree

/-! Generated by scripts/controller_certificate.py. The tree stores proofs
alongside short lists; its bounded traversal reconstructs the original table. -/

@[expose] public section
namespace @machine@.Controller

set_option maxRecDepth 100000
"""
    source += f"\nabbrev SegmentIndex := Fin {count}\n"
    source += lookup_tree("checkedChunks", "{xs : List Segment // xs.all Segment.check = true}",
                          [f"⟨chunk{j}, chunk{j}_checked⟩" for j in range(chunks)])
    source += f"""
def orderedChunks : List (List Segment) :=
  (List.range {chunks}).map (fun i => (checkedChunks.get i).val)

theorem orderedChunks_flatten : orderedChunks.flatten = segments := by
  have order : orderedChunks = [{", ".join(f"chunk{j}" for j in range(chunks))}] := by rfl
  rw [order]
  simp only [segments, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem orderedChunks_full :
    orderedChunks.dropLast.all (fun xs => xs.length == 32) = true := by rfl

theorem segments_length : segments.length = {count} := by
  rw [← orderedChunks_flatten, List.length_flatten]
  rfl

end @machine@.Controller
"""
    return source


def wire_groups_source(count):
    """Bound each wiring proof by checking one group of 32 logical sites."""
    groups = (count + 31) // 32
    source = f"""module

public import @machine@.Controller.WireDefinitions

/-! Generated by scripts/controller_certificate.py. Kernel check of every
logical site, with the final group truncated at the program size. -/

@[expose] public section
namespace @machine@.Controller.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkGroup (group : Fin {groups}) : Bool :=
  (List.range 32).all (fun offset =>
    if bound : group.val * 32 + offset < {count} then
      checkSite ⟨group.val * 32 + offset, bound⟩ else true)

"""
    for j in range(groups):
        source += f"theorem group{j}_checked : checkGroup {j} = true := by rfl\n"
    source += f"""
theorem groups_checked : ∀ group : Fin {groups}, checkGroup group = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨{", ".join(f"group{j}_checked" for j in range(groups))}, trivial⟩

end @machine@.Controller.Certificate
"""
    return source


def lean_outputs(program, support, issued, routes, segments):
    labels = sorted(program)
    index = {pc: k for k, pc in enumerate(labels)}
    instructions = []
    for pc in labels:
        i = program[pc]
        if i is None:
            instructions.append(".halt")
        elif i.operation == "+":
            instructions.append(f".inc {i.register} {index[i.targets[0]]}")
        else:
            instructions.append(f".decNZ {i.register} {index[i.targets[1]]} {index[i.targets[0]]}")
    heading = '''module

public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.Encoding.LookupTree

/-! A register program generated from the @rows@ literal postfix rows and the
macro expansion checked by the controller certificate. The physical register order
is O,T,R,B,C,L,S,W. This definition makes no correctness assertion. -/

@[expose] public section
namespace @machine@.RegisterProgram
set_option maxRecDepth 100000
open OpenTuring.RegisterMachine
'''
    source = heading + f"\nabbrev Label := Fin {len(labels)}\nabbrev Register := Fin 8\n"
    source += lookup_tree("originalLabels", "Nat", [str(pc) for pc in labels])
    source += lookup_tree("instructions", "Instruction Register Label", instructions)
    source += "\ndef program : Program Register Label := fun pc => instructions.get pc.val\n"
    source += f"\ndef coldEntry : Label := {index[2011]}\ndef terminal : Label := {index[HALT]}\n"
    source += lookup_tree("supportMasks", "Nat", [str(mask(support[pc])) for pc in labels])
    source += "\nend @machine@.RegisterProgram\n"
    data = '''module

public import @machine@.Controller.Definitions

/-! Finite controller observations generated from the literal transition table.
Each segment is replayed by the Lean kernel in Controller.Checked. -/

@[expose] public section
namespace @machine@.Controller
set_option maxRecDepth 100000
'''
    # Inline each observation once in a bounded chunk. The first is also
    # the default (provably never selected) for the optimized index.
    def observation(segment):
        fields = ("state", "head", "address", "duration", "target", "result")
        return "⟨" + ", ".join(str(segment[k]) for k in fields) + "⟩"

    data += f"\ndef segment0 : Segment := {observation(segments[0])}\n"
    chunks = (len(segments) + 31) // 32
    for chunk in range(chunks):
        indices = range(chunk * 32, min((chunk + 1) * 32, len(segments)))
        items = ["segment0" if j == 0 else observation(segments[j]) for j in indices]
        data += f"\ndef chunk{chunk} : List Segment := [\n  " + ",\n  ".join(items) + "]\n"
    data += "\ndef segments : List Segment :=\n  " + " ++\n  ".join(f"chunk{j}" for j in range(chunks)) + "\n"
    checked = "module\n\npublic import @machine@.Controller.Data\n\n/-! Kernel replay of every finite controller segment. -/\n\n@[expose] public section\nnamespace @machine@.Controller\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    for chunk in range(chunks):
        checked += f"\ntheorem chunk{chunk}_checked : chunk{chunk}.all Segment.check = true := by decide +kernel\n"
    checked += "\ntheorem all_checked : segments.all Segment.check = true := by\n  simp only [segments, List.all_append, " + ", ".join(f"chunk{j}_checked" for j in range(chunks)) + ", Bool.true_and]\n"
    checked += "\ntheorem segment_checked (s : Segment) (member : s ∈ segments) : s.check = true :=\n  List.all_eq_true.mp all_checked s member\n\nend @machine@.Controller\n"
    data += "\nend @machine@.Controller\n"
    def wire_module(body, *, prerequisite=None):
        imports = "" if prerequisite is None else f"public import @machine@.Controller.{prerequisite}\n"
        return f"""module

{imports}public import @machine@.RegisterProgram

/-! Issued words and indexed routes for the literal controller. -/

@[expose] public section
namespace @machine@.Controller.Certificate
open @machine@.RegisterProgram
set_option maxRecDepth 100000
{body}
end @machine@.Controller.Certificate
"""

    issue_words = [issued.get(pc, (0, 0)) for pc in labels]
    words = lookup_tree("issueWords", "Fin @states@ × Nat", [f"({q}, {addr})" for q, addr in issue_words])
    words += "\ndef word (pc : Label) : Fin @states@ × Nat := issueWords.get pc.val\n"
    words += "\ndef mask (pc : Label) (r : Register) : Bool := (supportMasks.get pc.val).testBit r.val\n"
    # Every branch owns one route. Store its whole sequence directly, including
    # any forced-zero steps. None is the unique cold entry, not a branch.
    links = {}
    for route in routes:
        key = route["predecessor"]
        key = None if key is None else tuple(key)
        if key in links:
            raise ValueError(f"Duplicate route predecessor: {key}")
        items = []
        for k in route["segments"]:
            extra = f"some {segments[k]['forced_zero']}" if "forced_zero" in segments[k] else "none"
            items.append(f"({k}, {extra})")
        links[key] = "[" + ", ".join(items) + "]"
    branches = f"\ndef coldRoute : Route := indexedRoute {links.pop(None)}\n"
    for branch, name in ((0, "positive"), (1, "zero")):
        branches += lookup_tree(name + "Indices", "List (SegmentIndex × Option (Fin 8))",
                                [links.pop((pc, branch), "[]") for pc in labels])
        branches += f"\ndef {name}Route (pc : Label) : Route := indexedRoute ({name}Indices.get pc.val)\n"
    if links:
        raise ValueError("Unknown branch in route table")
    wire_imports = "module\n\npublic import @machine@.Controller.WireWords\npublic import @machine@.Controller.WireRoutes\n"
    return {"formalization/@machine@/RegisterProgram.lean": source,
            "formalization/@machine@/Controller/Data.lean": data,
            "formalization/@machine@/Controller/Checked.lean": checked,
            "formalization/@machine@/Controller/IndexedData.lean": indexed_source(len(segments), chunks),
            "formalization/@machine@/Controller/WireGroups.lean": wire_groups_source(len(labels)),
            "formalization/@machine@/Controller/WireWords.lean": wire_module(words),
            "formalization/@machine@/Controller/WireRoutes.lean": wire_module(branches, prerequisite="Indexed"),
            "formalization/@machine@/Controller/WireData.lean": wire_imports}


def main(machine, expected, row_count):
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    table = machine.read_table()
    assembled = assemble(word for _, word in machine.rows())
    program, entries = assembled.code, assembled.entries
    support, issued, routes, segments = certify(table, program, machine.states)
    report = dict(instructions=len(program) - 1, issue_words=len(issued), phases=len(routes),
                  segments=len(segments), forced_zero=sum("forced_zero" in s for s in segments),
                  longest=max(sum(segments[k]["duration"] for k in r["segments"]) for r in routes),
                  row_entries=entries)
    if report != expected:
        raise ValueError(("Certificate statistics changed", report))
    generated = lean_outputs(program, support, issued, routes, segments)
    outputs = {name.replace("@machine@", machine.name):
               text.replace("@machine@", machine.name).replace("@states@", str(machine.states))
                   .replace("@rows@", row_count)
               for name, text in generated.items()}
    outputs["data/controller.json"] = json.dumps(dict(report=report, issued=issued,
        routes=routes, segments=segments), separators=(",", ":"), sort_keys=True) + "\n"
    for name, content in outputs.items():
        destination = machine.root / name
        if args.write:
            destination.parent.mkdir(parents=True, exist_ok=True)
            if not destination.is_file() or destination.read_text() != content:
                destination.write_text(content)
        elif not destination.is_file() or destination.read_text() != content:
            raise SystemExit(f"Generated content differs: {name}; use --write")
    print(json.dumps(report, sort_keys=True))
