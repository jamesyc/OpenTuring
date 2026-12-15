module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ApplicativeTransfer

set_option warningAsError true
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.Applicative.finite_refutation]
