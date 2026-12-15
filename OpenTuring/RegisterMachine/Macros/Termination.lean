module
public import OpenTuring.RegisterMachine.Macros

/-! Finite native walks preserve and reflect eventual halting. Distinct
endpoints also certify that a walk consumes a positive number of steps. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.Macros
variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]
  {program : Program Reg Label} {before after : State Reg Label}

theorem Walk.halts_iff (walk : Walk program before after) :
    OpenTuring.PartialRun.Halts (step program) before ↔ OpenTuring.PartialRun.Halts (step program) after := by
  obtain ⟨n, run⟩ := walk
  exact OpenTuring.PartialRun.halts_iff_of_advance run

theorem Walk.positive_of_ne (walk : Walk program before after) (different : before ≠ after) :
    ∃ n, 0 < n ∧ OpenTuring.PartialRun.advance (step program) before n = some after := by
  obtain ⟨n, run⟩ := walk
  cases n with
  | zero => exact (different (Option.some.inj run)).elim
  | succ n => exact ⟨n + 1, Nat.zero_lt_succ n, run⟩

end OpenTuring.RegisterMachine.Macros
