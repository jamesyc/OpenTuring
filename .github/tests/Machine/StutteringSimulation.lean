module

import OpenTuring.Machine.StutteringSimulation

set_option warningAsError true in
assert_not_imported Mathlib Foundation OpenTuring.Theory.ZF.Axioms

open OpenTuring.Machine.Simulation OpenTuring.PartialRun

private def countdown : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

private def alreadyStopped (_ : Unit) : Option Unit := none

/-- All countdown operations are silent in the target. The decreasing rank,
not a forced positive target segment, accounts for their termination. -/
private theorem simulation :
    StutteringSimulation countdown alreadyStopped (fun _ _ => True)
      (fun n _ => n) (· < ·) where
  wellFounded := Nat.lt_wfRel.wf
  halt := fun {s c} _ _ => ⟨0, c, rfl, rfl⟩
  advance := by
    intro s t c _ edge
    cases s with
    | zero => cases edge
    | succ n =>
      have eq : n = t := Option.some.inj edge
      subst t
      exact ⟨0, c, rfl, True.intro, fun _ => Nat.lt_succ_self n⟩

example (n : Nat) : Halts countdown n :=
  (simulation.halts_iff True.intro).mp ⟨0, (), rfl, rfl⟩

example (n : Nat) : Terminates countdown n :=
  simulation.terminates_of_halts True.intro ⟨0, (), rfl, rfl⟩
