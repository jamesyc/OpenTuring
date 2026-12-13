module
import OpenTuring.Theory.I0.Reverse

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.Theory.I0 OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [Countable V]

example (model : V↓[ℒₛₑₜ] ⊧* rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M), letI := s
      M↓[ℒₛₑₜ] ⊧* zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ :=
  exists_i0_model_preserving_arithmetic model
