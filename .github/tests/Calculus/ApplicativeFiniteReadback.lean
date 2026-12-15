module
import OTAxiomCheck
import OpenTuring.Calculus.Applicative.FirstOrder.FiniteReadback

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.readback_true,
  `OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation.readback_not_refutable]
