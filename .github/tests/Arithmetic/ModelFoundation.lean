module
import OTAxiomCheck
import OpenTuring.Arithmetic.NativePA.BoundedSyntax

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PA
assert_not_imported OpenTuring.Theory.NFU.FixedZF

open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA

variable {A : Type} [L_arith.Structure A] [Fact (A ⊨ OpenTuring.Arithmetic.Model.PA)]

example : (OrderedCarrier A)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := OrderedCarrier.foundation_paModel

example (p : L_arith.Sentence) :
    (OrderedCarrier A)↓[ℒₒᵣ] ⊧ ofBoundedSentence p ↔ A ⊨ p :=
  ofBoundedSentence_ordered p

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Model.OrderedCarrier.foundation_formula_defined,
  `OpenTuring.Arithmetic.Model.OrderedCarrier.foundation_paModel,
  `OpenTuring.Arithmetic.NativePA.ofBoundedSentence_eval,
  `OpenTuring.Arithmetic.NativePA.ofBoundedSentence_ordered]
