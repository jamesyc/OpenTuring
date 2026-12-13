module
public import OpenTuring.Theory.I0.Reverse
public import OpenTuring.SetTheory.CountableModels

/-! Arithmetic consequences of the rank-to-I₀ model construction. -/
public section
namespace OpenTuring.Theory.I0
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.OmegaInterpretation

/-- A proof in ZFC + I₀ excluding an arithmetic event also excludes it in the
rank theory. The two models agree on the event at their own internal ω. -/
theorem rankChoice_proves_negation {φ : ArithmeticSentence} :
    zfcI0 ⊢ ∼(arithmeticTranslation.translate φ) → rankChoiceTheory ⊢ ∼(arithmeticTranslation.translate φ) := by
  intro denied
  refine OpenTuring.SetTheory.CountableModels.transfer_negation (S := rankChoiceTheory) (T := zfcI0)
    (p := arithmeticTranslation.translate φ) ?_ denied
  intro V _ _ _ model event
  obtain ⟨N, inhabited, structureN, axioms, agrees⟩ := exists_i0_model_preserving_arithmetic model
  exact ⟨N, inhabited, structureN, axioms, (agrees φ).mp event⟩

end OpenTuring.Theory.I0
