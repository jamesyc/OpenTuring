module
import OTAxiomCheck
import OpenTuring.RegisterMachine.Bypass
import OpenTuring.RegisterMachine.Macros
import OpenTuring.RegisterMachine.Macros.Termination
import OpenTuring.Encoding.Pairing.Cantor.Stack
import OpenTuring.RegisterMachine.Decoder.Forward
import OpenTuring.RegisterMachine.RegisterGuard

/-! Exact logical-axiom dependencies for native finite-run macro contracts.
No arithmetic or set-theoretic axiom is admitted by these interfaces. -/
run_cmd OTAxiomCheck.check .exact [] [
  `OpenTuring.RegisterMachine.Macros.Walk.positive_of_ne,
  `OpenTuring.PartialRun.advance_append,
  `OpenTuring.PartialRun.advance_join]
run_cmd OTAxiomCheck.check .exact [`propext] [
  `OpenTuring.Encoding.Pairing.Cantor.pack_append,
  `OpenTuring.RegisterMachine.advance_guardRegisters,
  `OpenTuring.RegisterMachine.DecoderSoundness.forwardSimulation,
  `OpenTuring.PartialRun.advance_freeze,
  `OpenTuring.PartialRun.freeze_of_advance,
  `OpenTuring.PartialRun.advance_of_freeze,
  `OpenTuring.PartialRun.halts_iff_freeze,
  `OpenTuring.Machine.Simulation.SegmentSimulation.of_prefix,
  `OpenTuring.RegisterMachine.halts_bypass_iff,
  `OpenTuring.RegisterMachine.Macros.clear,
  `OpenTuring.RegisterMachine.Macros.Walk.halts_iff]
run_cmd OTAxiomCheck.check .exact [`propext, `Quot.sound] [
  `OpenTuring.Machine.Simulation.ForwardSimulation.lift_run,
  `OpenTuring.RegisterMachine.Macros.move,
  `OpenTuring.RegisterMachine.Macros.copy,
  `OpenTuring.RegisterMachine.Macros.double,
  `OpenTuring.RegisterMachine.Macros.pair,
  `OpenTuring.RegisterMachine.Macros.unpair_loop,
  `OpenTuring.RegisterMachine.Macros.unpair,
  `OpenTuring.Encoding.Pairing.Cantor.pack_borrow]
