module
import OTAxiomCheck
import OpenTuring.Theory.NFU.FiniteEvaluationPreparation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
  OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra.members_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra.firstGraph_function,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra.secondGraph_isFunction,
  `OpenTuring.Theory.NFU.SetModel.fixed_evaluation_height,
  `OpenTuring.Theory.NFU.SetModel.fixed_evaluation_cutoff,
  `OpenTuring.Theory.NFU.SetModel.fixed_finite_evaluation_preparation,
  `OpenTuring.Theory.NFU.SetModel.fixed_satisfaction_of_inner]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Theory.NFU OpenTuring.SetTheory.Classes
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

/-- An arbitrary fixed-world cutoff has its actual inner-world preimage,
and the source partition height equals the successor of the sample arity. -/
example {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
    (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
    (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E) :
    letI := model.fixed_foundationZF cs infinity
    letI : (ConstructiblePoint (∅ : model.FixedPoint))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : model.FixedPoint)
    ∀ cutoff : arithmeticTranslation.Model model.FixedPoint,
      ∃ inner : arithmeticTranslation.Model (ConstructiblePoint (∅ : model.FixedPoint)),
        inner.val.val = cutoff.val ∧
          (model.fixedSquareContext cs).succ (10*inner+15).val.val = (10*cutoff+16).val :=
  model.fixed_evaluation_cutoff cs infinity
