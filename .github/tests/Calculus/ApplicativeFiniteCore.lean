module
import OTAxiomCheck
import OpenTuring.Calculus.Applicative.FirstOrder.FiniteCore

set_option warningAsError true
assert_not_imported OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels
  OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.preserves_positive,
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.termValue_positive,
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.instance_eval,
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.core_not_refutable]
