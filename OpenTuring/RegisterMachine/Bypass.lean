module
public import OpenTuring.Machine.Simulation
public import OpenTuring.RegisterMachine.Basic

/-! Jump elimination for native register programs. A replacement can inline
the destination of a jump when the destination itself is not a jump. -/

@[expose] public section

namespace OpenTuring.RegisterMachine
open OpenTuring.Machine.Simulation (SegmentSimulation)

variable {R : Type u} {Q : Type v}

def Bypasses (source target : Program R Q) : Prop :=
  ∀ q, target q = source q ∨
    ∃ dst, source q = .jmp dst ∧ target q = source dst ∧ ∀ q', source dst ≠ .jmp q'

/-- The original machine performs zero or one jumps before executing the
replacement instruction. This native argument does not need to inspect it. -/
theorem Bypasses.simulation [DecidableEq R] {source target : Program R Q}
    (valid : Bypasses source target) : SegmentSimulation (step target) (step source) Eq := by
  apply SegmentSimulation.of_prefix
  intro s
  rcases valid s.pc with unchanged | ⟨dst, jump, inline, _⟩
  · exact ⟨0, s, rfl, by simp only [step, unchanged]⟩
  · exact ⟨1, ⟨dst, s.regs⟩, by simp [step, jump], by simp only [step, inline]⟩

theorem halts_bypass_iff [DecidableEq R] (source target : Program R Q) (valid : Bypasses source target)
    (start : State R Q) : OpenTuring.PartialRun.Halts (step source) start ↔ OpenTuring.PartialRun.Halts (step target) start :=
  valid.simulation.halts_iff rfl

end OpenTuring.RegisterMachine
