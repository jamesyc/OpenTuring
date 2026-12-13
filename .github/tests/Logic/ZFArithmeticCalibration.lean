module
import OpenTuring.Logic.ArithmeticCalibration
import OpenTuring.SetTheory.Omega.Translation


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment

example {T : ArithmeticTheory} [T.Δ₁] {claim : SetTheorySentence}
    (calibrated : OpenTuring.Logic.ArithmeticCalibration (𝗭𝗙 : SetTheory)
      OpenTuring.OmegaInterpretation.arithmeticTranslation.translate T claim)
    [Consistent (𝗭𝗙 : SetTheory)] : ¬ (𝗭𝗙 : SetTheory) ⊢ ∼claim :=
  calibrated.neg_unprovable inferInstance
