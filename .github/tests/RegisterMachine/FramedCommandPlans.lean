module

import OpenTuring.RegisterMachine.CantorStack.CommandPlans

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NF.CantorianSets
  OpenTuring.Theory.NFU.Axioms OpenTuring.Theory.ZF.Axioms

open OpenTuring OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.Macros OpenTuring.RegisterMachine.CantorStack.CommandPlans
open OpenTuring.Search.ProofCommands

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg] (exec : Execution Reg Label)

/-- The last pop can expose an alarm-valued bottom without observing it. -/
example (p : Nat) (positive : 0 < exec.goal) :
    Walk exec.program (exec.start (input p) exec.goal 0) (exec.finish (input p) exec.goal 0) := by
  apply exec.plan_walk
  · exact positive
  · change ¬Hit exec.rows exec.imp exec.goal (input p) (exec.sourcePlan (input p) 0).word
    rw [Execution.sourcePlan, plan_zero]
    change ¬Hit exec.rows exec.imp exec.goal (input p) [.pop 0]
    rw [hit_cons_iff]
    exact fun h => h.elim (fun ⟨_, _, h⟩ => (Nat.ne_of_lt positive) h)
      (not_hit_nil exec.rows exec.imp exec.goal _)

/-- A pop with an alarm already in the cache halts before refill. -/
example (p bottom : Nat) (positive : 0 < bottom) :
    PartialRun.Halts (RegisterMachine.step exec.program)
      (exec.start ⟨0, [], exec.goal, p⟩ bottom 0) := by
  apply exec.plan_halts _ _ _ positive
  rw [Execution.sourcePlan, plan_zero]
  change Hit exec.rows exec.imp exec.goal ⟨0, [], exec.goal, p⟩ [.pop 0]
  exact (hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mpr (Or.inl ⟨0, rfl, rfl⟩)
