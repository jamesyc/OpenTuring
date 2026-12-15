module
import OpenTuring.Machine.Simulation.Forward

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring OpenTuring.Machine.Simulation

private def source : Bool → Option Bool
  | false => some true
  | true => none
private def target (n : Nat) : Option Nat := some (n + 1)
private def frame (b : Bool) (n : Nat) : Prop := n = if b then 2 else 0

-- The cut endpoint has no target halt. Its finite source step still consumes
-- two target transitions, showing why a finite-prefix interface is useful.
private theorem sim : ForwardSimulation source target frame := by
  constructor
  intro s t c represented next
  cases s with
  | true => cases next
  | false =>
      have result : t = true := (Option.some.inj next).symm
      subst t
      have start : c = 0 := represented
      subst c
      exact ⟨2, 2, by decide, rfl, rfl⟩

example : ∃ k d, 1 ≤ k ∧ PartialRun.advance target 0 k = some d ∧ d = 2 :=
  sim.lift_run (show frame false 0 from rfl)
    (show PartialRun.advance source false 1 = some true from rfl)
