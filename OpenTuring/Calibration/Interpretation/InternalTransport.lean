module
public import OpenTuring.Calibration.Interpretation.Certificates
public import OpenTuring.Arithmetic.Interpretation.CompanionTransport
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem graphAxiomStep [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : AxStep filterInterpretation arithmeticTheory graphTheory M :=
  Companion.axiomStep filterInterpretation

theorem marker_internal :
    (^∃ (markAt filterInterpretation (^#0 : M))) ∈ graphTheory.Δ₁Class := by
  have included : markerExists ∈ graphTheory := Or.inr List.mem_cons_self
  have quotes : (⌜markerExists⌝ : M) = ^∃ (markAt filterInterpretation (^#0 : M)) := by
    simp [markerExists,filterInterpretation,markAt,tq_eq,Sentence.quote_verum]
  rw [← quotes]
  simpa using included

theorem graph_refutation_of_arithmetic [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (templates : InterpFacts filterInterpretation graphTheory)
    (arithmeticRefutation : Bootstrapping.Provable arithmeticTheory (^⊥ : M)) :
    Bootstrapping.Provable graphTheory (^⊥ : M) :=
  refutation_of_interpretation filterInterpretation arithmeticTheory templates graphAxiomStep marker_internal arithmeticRefutation

end OpenTuring.Calibration
