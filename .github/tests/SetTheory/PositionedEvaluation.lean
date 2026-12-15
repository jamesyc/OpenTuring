module
import OTAxiomCheck
import OpenTuring.SetTheory.Recursion.PositionedEvaluationLaws
import OpenTuring.SetTheory.Order.DefaultSelection

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Supported.Tower
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Recursion.parameterRec_defined,
  `OpenTuring.SetTheory.Recursion.parameterRec_history,
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_defined,
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_equation,
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_mem,
  `OpenTuring.SetTheory.Recursion.PositionedEvaluation.eval_agrees,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.pick_spec,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.pick_fallback,
  `OpenTuring.SetTheory.Order.DefinableGlobalWellOrder.pick_congr]
