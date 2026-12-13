module
public import I3_276.Calibration.ModelSourceStep
public import I3_276.Proof.ModelAssembly
open OpenTuring (Store)

@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276
open OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- The verified literal table supplies the model-finite register simulation
and the all-zero entry required by the proof-search scheduler. -/
theorem modelBackend_of_decoder (sound : Search.DecoderCorrect) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : ModelBackend M := by
  refine ⟨Search.ModelStep.At, Search.ModelStep.codeMachine sound, ?_⟩
  have eq : schedulerCode (0 : M) 0 0 0 = Store.code (fun _ : (Fin 12) => (0 : M)) := by
    let empty : Store M (Fin 12) := fun _ => 0
    have zeroSet (r : Fin 12) : empty.set r 0 = empty := Store.set_same empty r
    unfold schedulerCode Scheduler.store
    congr 1
    change (((empty.set np 0).set pl 0).set fr 0).set tmp 0 = empty
    rw [zeroSet, zeroSet, zeroSet, zeroSet]
  rw [eq]
  exact Search.ModelStep.scheduler

end I3_276
