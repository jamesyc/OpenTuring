"""Emit outer macro shape checks and rank scripts from the assembler trace."""
import argparse

from .assembly import assemble

SYMBOL = dict(A="rank", B="parameter", C="cache", Z="zero", **{"*":"apply", "+":"successor"})


def outputs(machine):
    rows = machine.rows()
    assembled = assemble(word for _, word in rows)
    program, entries = assembled.code, assembled.entries
    data = '''module

public import @machine@.Postfix

/-! Literal macro locations generated from the authorized postfix rows.
Each code theorem checks actual RegisterProgram instructions in Lean. -/
@[expose] public section
namespace @machine@.PostfixData
open @machine@.Postfix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    data += "\ndef entry : Calculus.Row → Nat\n"
    for (name, _), entry in zip(rows, entries, strict=True):
        data += f"  | .{name} => {entry}\n"
    data += "\ndef finish : Calculus.Row → Nat\n"
    finishes = [script[-1][2] for script in assembled.scripts]
    for (name, _), end in zip(rows, finishes, strict=True):
        data += f"  | .{name} => {end}\n"
    data += "\ndef script : Calculus.Row → Script\n"
    for (name, _), script in zip(rows, assembled.scripts, strict=True):
        items = [f"(.{SYMBOL[char]}, {target})" for _, char, target in script]
        data += f"  | .{name} => [" + ", ".join(items) + "]\n"
    data += '''
theorem code_checked (row : Calculus.Row) :
    Script.Code (script row) (entry row) (finish row) := by
  cases row <;> decide +kernel

theorem letters_checked (row : Calculus.Row) :
    Calculus.letters? row = some ((script row).map (fun item => item.1.letter)) := by
  cases row <;> decide +kernel

end @machine@.PostfixData
'''
    certificate = '''module

public import @machine@.RegisterMacros

/-! Each outer macro shape certifies its entire instruction block. Only
standalone control sites need separate checks. Startup accesses a few inner
sites directly; these facts are projections, not fresh certificate runs. -/
@[expose] public section
namespace @machine@.MacroCertificate
open OpenTuring.RegisterMachine
open @machine@.RegisterProgram @machine@.RegisterMacros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    # Startup needs only these projections and guarded control equations.
    cold_macros = {1909, 1925, 1978, 1986, 2011, 2027, 3002}
    cold_control = {0, 1, 29, 1800, 1943, 1944, 1946, 1947, 1948, 1949, 1951,
                    1952, 1971, 1977, 2045, 3000, 4000}
    projections = {8: "unpair_8.1", 9: "unpair_8.2.1", 11: "unpair_8.2.2.2.1",
                   13: "unpair_8.2.2.2.2.2.1", 14: "unpair_8.2.2.2.2.2.2.1",
                   16: "move_16.1", 17: "move_16.2", 2011: "push_2011.1.1"}
    if not projections.keys() <= assembled.covered:
        raise ValueError("Startup projection is not part of a checked macro block")
    for name, args in assembled.blocks:
        pc = args[0]
        if name == "move":
            shape = f"MoveAt {pc} {args[1]} {args[2]} {args[3]}"
        elif name == "copy":
            shape = f"CopyAt {pc} {args[1]} {args[2]} {args[3]} {args[4]}"
        elif name == "unpair":
            shape = f"UnpairAt {pc} {args[1]} {args[2]}"
        elif name == "pair":
            shape = f"PairAt {pc} {args[1]} {str(args[2]).lower()} {args[3]}"
        elif name == "push":
            source = "none" if args[1] is None else f"(some {args[1]})"
            shape = f"PushAt {pc} {source} {args[2]}"
        elif name == "star":
            shape = f"StarAt {pc} {args[1]}"
        else:
            raise ValueError(f"Unknown outer macro: {name}")
        certificate += f"theorem {name}_{pc} : {shape} := by decide +kernel\n"
        if pc in cold_macros:
            certificate += f"theorem cold_{name}_{pc} : {shape} beforeWordProgram := by\n"
            certificate += "  simpa (disch := decide) [PushAt, StarAt, PairAt, UnpairAt, MoveAt, CopyAt,\n    CantorStack.PushAt, CantorStack.StarAt, CantorStack.PairAt, CantorStack.UnpairAt,\n    CantorStack.MoveAt, CantorStack.CopyAt, Macros.PairCode, Macros.UnpairCode] using " + f"{name}_{pc}\n"

    certificate += "\n"
    for pc, i in sorted(program.items()):
        if pc >= 30000 or (pc in assembled.covered and pc not in projections):
            continue
        if i is None:
            instruction = ".halt"
        elif i.operation == "+":
            instruction = f".inc {i.register} (label {i.targets[0]})"
        else:
            instruction = f".decNZ {i.register} (label {i.targets[1]}) (label {i.targets[0]})"
        proof = projections.get(pc, "by decide +kernel")
        certificate += f"theorem instruction_{pc} : program (label {pc}) = {instruction} := {proof}\n"
        if pc in cold_control:
            lemma = "beforeWord_inc" if i.operation == "+" else "beforeWord_dec"
            certificate += f"theorem cold_instruction_{pc} : beforeWordProgram (label {pc}) = {instruction} :=\n"
            certificate += f"  ({lemma} _ _ " + ("_ " if i.operation == "-" else "") + f"_ (by decide)).mpr instruction_{pc}\n"

    certificate += '''
theorem coldEntry_eq : coldEntry = label 2011 := by decide +kernel
theorem terminal_eq : terminal = label 1976 := by decide +kernel

end @machine@.MacroCertificate
'''
    return {"PostfixData.lean": data, "MacroCertificate.lean": certificate}


def main(machine):
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, source in outputs(machine).items():
        path = machine.formal / name
        source = source.replace("@machine@", machine.name)
        if args.write:
            path.write_text(source)
        elif not path.is_file() or path.read_text() != source:
            raise SystemExit(f"Generated file differs: {name}")
    print("Macro source certificates agree.")
