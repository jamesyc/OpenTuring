module
import OTAxiomCheck
import OpenTuring.Theory.NF.ArithmeticInterpretation.BoundedSentences

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.Theory.NFU.FixedZF
assert_not_imported OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Theory.NF.ArithmeticInterpretation
open OpenTuring.Arithmetic.NativePA OpenTuring.Logic.Membership.Foundation
open OpenTuring.Arithmetic.Model
open OpenTuring.Theory.NF

example {V : Type} [SetStructure V] [Nonempty V]
    (model : SetModel (fun x y : V => x ∈ y)) : letI := numberStructure model
    (Numbers model)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := numbers_paModel model

example (U : SetTheory) [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] [𝗘𝗤 ℒₛₑₜ ⪯ U]
    (consistent : FFL.Entailment.Consistent U) : FFL.Entailment.Consistent (companion U) :=
  companion_consistent U consistent

example (U : SetTheory) [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] [𝗘𝗤 ℒₛₑₜ ⪯ U]
    (p : L_arith.Sentence) (proof : U ⊢ ∼toFoundation (arithmeticSentence p)) :
    companion U ⊢ ∼ofBoundedSentence p := bounded_absorb_neg U proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Logic.Membership.Foundation.ofBuilder_eval,
  `OpenTuring.Theory.NF.ArithmeticFormula.holds_withCanonical,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.numbers_paModel,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.reading,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.total_reading,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.interpretationFacts,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.companion_extends_pa,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.companion_consistent,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.internal_refutation,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.bounded_absorb,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.bounded_absorb_neg]
