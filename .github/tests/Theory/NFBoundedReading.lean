module
import OTAxiomCheck
import OpenTuring.Theory.NF.ArithmeticInterpretation.BoundedReading

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.CantorianSets
  OpenTuring.Theory.NFU.Syntax OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.ArithmeticInterpretation.bounded_reading,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.companion_of_bounded,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.companion_of_negative_bounded,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.negative_unprovable_of_forcing]
