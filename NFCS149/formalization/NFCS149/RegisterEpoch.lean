module

public import NFCS149.RegisterPlan

/-! The ordinary residual scheduler, specialized to the client’s calculus. -/
@[expose] public section
namespace NFCS149.RegisterEpoch

open OpenTuring OpenTuring.RegisterMachine OpenTuring.Machine.Simulation
open OpenTuring.RegisterMachine.CantorStack.CommandPlans
open NFCS149.RegisterProgram

abbrev Epoch := OpenTuring.RegisterMachine.CantorStack.CommandPlans.Epoch
abbrev found := RegisterPlan.execution.found
noncomputable abbrev next := RegisterPlan.execution.next
abbrev native := RegisterPlan.execution.native

theorem simulation : SegmentSimulation next (OpenTuring.RegisterMachine.step program)
    (fun e c => c = native e) :=
  RegisterPlan.execution.simulation

private theorem found_sound (e : Epoch) (hit : found e) : Calculus.Generated 2 :=
  Commands.source_hit_sound
    ⟨.proof Calculus.generated_zero, .proof Calculus.generated_zero, by simp [input]⟩ hit

private theorem found_complete (generated : Calculus.Generated 2) :
    ∃ index, ∀ parameter, found ⟨index, parameter⟩ := by
  obtain ⟨index, detects⟩ := Scheduler.detection_iff.mp generated
  exact ⟨index, fun parameter => detects (input parameter)⟩

theorem scheduler_halts_iff : PartialRun.Halts next ⟨0, 0⟩ ↔ Calculus.Generated 2 :=
  RegisterPlan.execution.scheduler_halts_iff found_sound found_complete

theorem native_halts_iff : PartialRun.Halts (OpenTuring.RegisterMachine.step program)
    (native ⟨0, 0⟩) ↔ Calculus.Generated 2 :=
  RegisterPlan.execution.native_halts_iff found_sound found_complete

end NFCS149.RegisterEpoch
