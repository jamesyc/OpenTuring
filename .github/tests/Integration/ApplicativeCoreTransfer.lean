module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ApplicativeCoreTransfer

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Foundation.InfinityCS
  OpenTuring.Theory.NFU.ApplicativeCantorian OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates.finite_refutation,
  `OpenTuring.Theory.NFU.Foundation.Applicative.core_finite_refutation]
