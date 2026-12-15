module
import OTAxiomCheck
import OpenTuring.RegisterMachine.ModelMacros.Cantor

/-! Exact transitive kernel assumptions of the nonstandard-value macro layer. -/
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.RegisterMachine.ModelMacros.Continuation.of_step,
  `OpenTuring.RegisterMachine.ModelMacros.clear,
  `OpenTuring.RegisterMachine.ModelMacros.move,
  `OpenTuring.RegisterMachine.ModelMacros.copy,
  `OpenTuring.RegisterMachine.ModelMacros.double,
  `OpenTuring.RegisterMachine.ModelMacros.pair,
  `OpenTuring.RegisterMachine.ModelMacros.unpair_offset,
  `OpenTuring.RegisterMachine.ModelMacros.unpair]
