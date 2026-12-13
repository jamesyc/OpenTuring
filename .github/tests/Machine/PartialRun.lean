module
import OpenTuring.Machine.PartialRun

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels

example (next : State → Option State) (start : State) :
    OpenTuring.PartialRun.advance next start 0 = some start := rfl

example (start : Nat) : OpenTuring.PartialRun.advance (fun _ => none) start 7 = none := rfl

example : OpenTuring.PartialRun.advance (fun n : Nat => some (n + 1)) 0 3 = some 3 := rfl
