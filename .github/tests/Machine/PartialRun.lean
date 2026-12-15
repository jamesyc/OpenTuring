module
import OpenTuring.Machine.PartialRun

set_option warningAsError true in
assert_not_imported Mathlib Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels

example (next : State → Option State) (start : State) :
    OpenTuring.PartialRun.advance next start 0 = some start := rfl

example (start : Nat) : OpenTuring.PartialRun.advance (fun _ => none) start 7 = none := rfl

example : OpenTuring.PartialRun.advance (fun n : Nat => some (n + 1)) 0 3 = some 3 := rfl

open OpenTuring.PartialRun

private def stopAtTwo (n : Nat) : Option Nat := if n < 2 then some (n + 1) else none

-- A terminal state is still a successful endpoint; only the next attempt fails.
example : freeze stopAtTwo 2 0 = 2 :=
  freeze_of_advance (show advance stopAtTwo 0 2 = some 2 from rfl)
example : freeze stopAtTwo 3 0 = 2 ∧ advance stopAtTwo 0 3 = none := ⟨rfl, rfl⟩
example : advance stopAtTwo 0 1 = some 1 :=
  advance_of_freeze rfl (by decide)
example : Halts stopAtTwo 0 := (halts_iff_freeze stopAtTwo 0).mpr ⟨2, rfl⟩
