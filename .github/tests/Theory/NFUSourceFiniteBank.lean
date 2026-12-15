module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.FiniteBank

set_option warningAsError true
assert_not_imported OpenTuring.Machine.PartialRun OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_satisfaction,
  `OpenTuring.Theory.NFU.SetModel.fixed_finite_satisfaction,
  `OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction.bank_valid_of_satisfaction,
  `OpenTuring.Theory.NFU.Foundation.FiniteBank.proves_bank]

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

/-- The exact source bank is an ordinary derivation in the displayed
theory, with no bank proof, finite truth set, or semantic bank hypothesis
supplied to this consumer. -/
example : withInfinityCS ⊢ FiniteSatisfaction.bankSentence := FiniteBank.proves_bank
