module
import OpenTuring.Arithmetic.Presentation.Effective
import OpenTuring.Calibration.Interpretation.Certificates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Calibration

private def selectionOnly : FilterTheoryConfig where
  selection := filterSentenceFor chosenOp .J .D
  equations := []

example {φ : ArithmeticSentence} (h : graphTheoryFor selectionOnly ⊢ translatedSentence φ) :
    arithmeticTheoryFor selectionOnly ⊢ φ :=
  arithmeticTheoryFor_admits selectionOnly h

-- The same calibrated theory can be presented by its Δ₁ predicate.
example {φ : ArithmeticSentence} (h : graphTheoryFor selectionOnly ⊢ translatedSentence φ) :
    (OpenTuring.Arithmetic.EffectivePresentation.ofDeltaOne (arithmeticTheoryFor selectionOnly)).padded ⊢ φ :=
  (OpenTuring.Arithmetic.EffectivePresentation.ofDeltaOne _).original_le_padded.pbl
    (arithmeticTheoryFor_admits selectionOnly h)
