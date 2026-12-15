module
import OTAxiomCheck
import OpenTuring.Theory.NF.FinitePresentation.WK.CantorianInternal

run_cmd OTAxiomCheck.check .exact [`propext] [
  `OpenTuring.Theory.NF.FinitePresentation.Comprehension.stratified]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FinitePresentation.setModel,
  `OpenTuring.Theory.NF.FinitePresentation.model_iff,
  `OpenTuring.Theory.NF.FinitePresentation.derives_iff,
  `OpenTuring.Theory.NF.FinitePresentation.withCS_derives_iff,
  `OpenTuring.Theory.NF.FinitePresentation.Foundation.models_theory_iff,
  `OpenTuring.Theory.NF.FinitePresentation.Foundation.withCS_consistent_iff,
  `OpenTuring.FirstOrder.FormulaInterpretation.Semantics.formula_value,
  `OpenTuring.FirstOrder.FiniteTheoryCoding.mem_class_iff,
  `OpenTuring.FirstOrder.RelationalCodeInclusion.formula,
  `OpenTuring.FirstOrder.RelationalCodeInclusion.subst_eq,
  `OpenTuring.FirstOrder.RelationalCodeInclusion.provable,
  `OpenTuring.Theory.NF.FinitePresentation.WK.formula_encode,
  `OpenTuring.Theory.NF.FinitePresentation.WK.axiomProof,
  `OpenTuring.Theory.NF.FinitePresentation.WK.csAxiomProof,
  `OpenTuring.Theory.NF.FinitePresentation.WK.internal_refutation,
  `OpenTuring.Theory.NF.FinitePresentation.WK.internal_withCS_refutation]
