module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer

set_option warningAsError true
assert_not_imported OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.RefutationReading.refutation_excludes_witness,
  `OpenTuring.Theory.NFU.Foundation.RefutationReading.refutation_excludes_exists,
  `OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer.internal_refutation,
  `OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer.applicative_refutation]
