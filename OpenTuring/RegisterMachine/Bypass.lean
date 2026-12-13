module
public import OpenTuring.Machine.Simulation
public import OpenTuring.RegisterMachine.Basic

/-! Jump elimination for native register programs. A replacement can inline
the destination of a jump when the destination itself is not a jump. -/

@[expose] public section

namespace OpenTuring.RegisterMachine
open OpenTuring.Machine.Simulation (Terminates)

variable {R : Type u} {Q : Type v}

def Bypasses (source target : Program R Q) : Prop :=
  ∀ q, target q = source q ∨
    ∃ dst, source q = .jmp dst ∧ target q = source dst ∧ ∀ q', source dst ≠ .jmp q'

private theorem terminates_of_step_eq {S : Type u} {next : S → Option S} {s t : S}
    (same : next s = next t) (halts : Terminates next t) : Terminates next s := by
  cases halts with
  | stop stopped => exact .stop (same.trans stopped)
  | advance edge rest => exact .advance (same.trans edge) rest

theorem halts_bypass_iff [DecidableEq R] (source target : Program R Q) (valid : Bypasses source target)
    (start : State R Q) : OpenTuring.PartialRun.Halts (step source) start ↔ OpenTuring.PartialRun.Halts (step target) start := by
  rw [← Terminates.iff_halts, ← Terminates.iff_halts]
  constructor
  · intro finished
    induction finished with
    | @stop s stopped =>
      rcases valid s.pc with unchanged | ⟨_, jump, _, _⟩
      · exact .stop (by simpa [step, unchanged] using stopped)
      · simp [step, jump] at stopped
    | @advance s t edge _ ih =>
      rcases valid s.pc with unchanged | ⟨dst, jump, inline, terminal⟩
      · exact .advance (by simpa [step, unchanged] using edge) ih
      · have landed : t = ⟨dst, s.regs⟩ := by simpa [step, jump, eq_comm] using edge
        subst t
        have destination : target dst = source dst := by
          rcases valid dst with h | ⟨_, h, _, _⟩
          · exact h
          · exact (terminal _ h).elim
        exact terminates_of_step_eq (by simp [step, inline, destination]) ih
  · intro finished
    induction finished with
    | @stop s stopped =>
      rcases valid s.pc with unchanged | ⟨dst, jump, inline, _⟩
      · exact .stop (by simpa [step, unchanged] using stopped)
      · refine .advance (t := ⟨dst, s.regs⟩) (by simp [step, jump]) ?_
        exact .stop (by simpa [step, inline] using stopped)
    | @advance s t edge _ ih =>
      rcases valid s.pc with unchanged | ⟨dst, jump, inline, _⟩
      · exact .advance (by simpa [step, unchanged] using edge) ih
      · refine .advance (t := ⟨dst, s.regs⟩) (by simp [step, jump]) ?_
        exact .advance (by simpa [step, inline] using edge) ih

end OpenTuring.RegisterMachine
