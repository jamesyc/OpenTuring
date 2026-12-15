module
public import OpenTuring.Logic.Refutation
public import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! Second incompleteness for an arithmetic event forced by actual internal
refutations. The event is an ordinary fixed arithmetic sentence, and the
forcing theorem must hold in every PA model, including nonstandard models. -/
@[expose] public section
namespace OpenTuring.Logic
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

variable (T : ArithmeticTheory) [T.Δ₁] [𝗣𝗔 ⪯ T]

theorem consistency_of_negative_forcing (event : ArithmeticSentence)
    (forces : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Bootstrapping.Provable T (^⊥ : M) → M↓[ℒₒᵣ] ⊧ event)
    (negative : T ⊢ ∼event) : T ⊢ T.standardProvability.con := by
  apply Arithmetic.complete.{0} T _
  intro M _ valid
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (T := 𝗣𝗔) valid
  have absent : ¬M↓[ℒₒᵣ] ⊧ event := by
    simpa [models_iff] using models_of_provable valid negative
  exact models_consistency_of_refutation_implies T (forces M) absent

theorem negative_unprovable_of_refutation_forcing [FFL.Entailment.Consistent T]
    (event : ArithmeticSentence)
    (forces : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Bootstrapping.Provable T (^⊥ : M) → M↓[ℒₒᵣ] ⊧ event) : ¬T ⊢ ∼event := by
  let : 𝗜𝚺₁ ⪯ T := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  exact unprovable_of_consistency_transfer T (consistency_of_negative_forcing T event forces)

end OpenTuring.Logic
