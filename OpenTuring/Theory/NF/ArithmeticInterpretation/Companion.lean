module
public import OpenTuring.Theory.NF.ArithmeticInterpretation.Reading
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Coding
public import OpenTuring.Arithmetic.Interpretation.SetModelFacts
public import OpenTuring.Arithmetic.Interpretation.CompanionSemantics
public import OpenTuring.Arithmetic.Interpretation.CompanionTransport

/-! An effective arithmetic companion for every effectively presented
extension of pure NF. The fixed interpretation and its PA base are derived
here from NF; an extension supplies only its actual axiom checker. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Arithmetic.Interpretation

variable (U : SetTheory) [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U]

noncomputable abbrev companion : ArithmeticTheory := Companion.theory interpretation U

omit [U.Δ₁] in
theorem interpretationFacts [𝗘𝗤 ℒₛₑₜ ⪯ U] : InterpFacts interpretation U := by
  apply facts_of_total_readings
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  exact ⟨Numbers model,numberStructure model,projection model,total_reading model⟩

variable {V : Type} [SetStructure V] [Nonempty V]
    (model : SetModel (fun x y : V => x ∈ y))

omit [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] in
theorem models_translated (p : ArithmeticSentence) : letI := numberStructure model
    V↓[ℒₛₑₜ] ⊧ Companion.translatedSentence interpretation p ↔
      (Numbers model)↓[ℒₒᵣ] ⊧ p := by
  let := numberStructure model
  apply Companion.models_translated (projection model)
  · exact ⟨Classical.choice ‹Nonempty V›,by simp [interpretation,totalized]⟩
  · exact fun e _ => total_reading model e

omit [FinitePresentation.Foundation.theory ⪯ U] in
theorem models_companion (valid : V↓[ℒₛₑₜ] ⊧* U) : letI := numberStructure model
    (Numbers model)↓[ℒₒᵣ] ⊧* companion U := by
  let := numberStructure model
  apply ((Companion.presentation interpretation U).models_iff (Numbers model)).mpr
  refine ⟨?_⟩
  intro p proof
  exact (models_translated model p).mp (models_of_provable valid proof)

theorem companion_extends_pa [𝗘𝗤 ℒₛₑₜ ⪯ U] : 𝗣𝗔 ⪯ companion U := by
  apply WeakerThan.ofAxm!
  intro p member
  apply Companion.theory_admits
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  apply (models_translated model p).mpr
  let := numberStructure model
  let := numbers_paModel model
  exact Theory.models (T := 𝗣𝗔) (Numbers model) member

theorem companion_consistent [𝗘𝗤 ℒₛₑₜ ⪯ U] (consistent : FFL.Entailment.Consistent U) :
    FFL.Entailment.Consistent (companion U) := by
  apply consistent_iff_unprovable_bot.mpr
  intro proof
  apply (consistent_iff_unprovable_bot.mp consistent)
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  let := numberStructure model
  have contradiction := models_of_provable (models_companion U model valid) proof
  exact False.elim contradiction

omit [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] in
theorem marker_inhabited [𝗘𝗤 ℒₛₑₜ ⪯ U] : U ⊢ ∃¹ interpretation.mark := by
  apply SetTheory.complete.{0}
  intro V _ _ _
  exact ⟨Classical.choice ‹Nonempty V›,trivial⟩

open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem internal_refutation [𝗘𝗤 ℒₛₑₜ ⪯ U]
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable (companion U) (^⊥ : M)) :
    Bootstrapping.Provable U (^⊥ : M) :=
  Companion.refutation interpretation (interpretationFacts U)
    (marker_sequent interpretation (marker_inhabited U)) proof

end OpenTuring.Theory.NF.ArithmeticInterpretation
