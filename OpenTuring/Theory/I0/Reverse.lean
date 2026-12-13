module
public import OpenTuring.SetTheory.Rank.FoundationRankChoice
public import OpenTuring.Theory.I0.Iteration.ReverseModel

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Choice OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V]

/-- Every countable model of the rank self-embedding theory with pointed
dependent choice has an arithmetic-equivalent model of ZFC with I₀. -/
theorem exists_i0_model_preserving_arithmetic [Countable V]
    (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M), letI := s
      M↓[ℒₛₑₜ] ⊧* zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ h => model.models_set (.inl h)⟩
  exact OpenTuring.SetTheory.Forcing.models_i0_preserving_arithmetic model

end OpenTuring.Theory.I0
