module
import OpenTuring.Logic.ArithmeticCalibration


set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms
  OpenTuring.SetTheory.Omega.Translation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open OpenTuring.Logic

example {T : ArithmeticTheory} [T.Δ₁] {claim : ArithmeticSentence}
    (calibrated : ArithmeticCalibration 𝗣𝗔 id T claim)
    (consistent : Consistent (𝗣𝗔 : ArithmeticTheory)) :
    ¬ (𝗣𝗔 : ArithmeticTheory) ⊢ ∼claim :=
  calibrated.neg_unprovable consistent
