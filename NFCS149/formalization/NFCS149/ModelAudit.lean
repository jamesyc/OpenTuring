module
import Lean
import NFCS149.ModelCommand
import NFCS149.ModelStartup
import NFCS149.ModelPhysicalStartup
import NFCS149.ModelCalibration
import NFCS149.ModelSourceSafety
import NFCS149.ModelCompiler.Proofs
import NFCS149.ModelCompleteness

/-! Exact assumptions of the completed arbitrary-model execution components. -/
open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `OpenTuring.Arithmetic.Model.Iteration.defined,
    `OpenTuring.Arithmetic.Model.Iteration.total,
    `OpenTuring.Arithmetic.Model.Iteration.unique,
    `OpenTuring.RegisterMachine.ModelMacros.Continuation.of_native,
    `NFCS149.ModelPostfix.row_continuation,
    `NFCS149.ModelRows.positive_loop,
    `NFCS149.ModelRows.batch_loop,
    `NFCS149.ModelCompare.compare,
    `NFCS149.ModelWord.fields,
    `NFCS149.ModelWord.safe_alarm,
    `NFCS149.ModelWord.alarm_halts,
    `NFCS149.ModelWord.refill,
    `NFCS149.ModelCalculus.last_row_comparison_misses,
    `NFCS149.ModelCommand.pop,
    `NFCS149.ModelCommand.compare,
    `NFCS149.ModelCommand.emit,
    `NFCS149.ModelCommand.pop_halts,
    `NFCS149.ModelStartup.cold_to_first_word,
    `NFCS149.ModelStartup.installed_to_epoch,
    `OpenTuring.RegisterMachine.ModelSimulation.encodedFrame_defined,
    `OpenTuring.RegisterMachine.ModelSimulation.SegmentSimulation.halts_iff,
    `OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic.increment,
    `OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic.decrement_positive,
    `OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic.decrement_zero,
    `OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic.capCode_ofNat,
    `NFCS149.ModelArithmetic.increment,
    `NFCS149.Controller.Model.route_sound,
    `NFCS149.Controller.Model.segmentSimulation,
    `NFCS149.Controller.Model.halts_iff,
    `NFCS149.ModelPhysicalStartup.internal_halts_iff_epoch,
    `OpenTuring.Arithmetic.Model.Iteration.defined_parameter,
    `OpenTuring.RegisterMachine.ModelMacros.IterationSimulation.halts_iff,
    `NFCS149.ModelRows.generated_total,
    `NFCS149.ModelRows.generated_unique,
    `NFCS149.ModelRows.output_defined,
    `NFCS149.ModelSource.advance,
    `NFCS149.ModelSource.alarm_halts,
    `NFCS149.ModelSource.next_defined,
    `NFCS149.ModelSource.simulation,
    `NFCS149.ModelSource.halts_iff,
    `NFCS149.internal_halts_iff_source,
    `NFCS149.ModelProofs.generated_defined,
    `NFCS149.ModelProofs.generated_mp,
    `NFCS149.ModelProofs.generated_shape,
    `NFCS149.ModelProofs.safe_mp,
    `NFCS149.ModelProofs.safe_two_iff,
    `NFCS149.ModelRows.output_safe,
    `NFCS149.ModelSource.next_good,
    `NFCS149.ModelSource.iteration_sound,
    `NFCS149.internal_generated_two_of_halting,
    `NFCS149.ModelRows.select_row,
    `NFCS149.ModelCompiler.drops,
    `NFCS149.ModelCompiler.reset,
    `NFCS149.ModelCompiler.shifts,
    `NFCS149.ModelCompiler.builds_row,
    `NFCS149.ModelCompiler.builds_mp,
    `NFCS149.ModelCompiler.builds_of_generated,
    `NFCS149.ModelCompiler.halting_word,
    `NFCS149.ModelPlan.zero_drain,
    `NFCS149.ModelPlan.emitted_length,
    `NFCS149.ModelPlan.complete,
    `NFCS149.ModelPlan.epoch_step,
    `NFCS149.ModelCompleteness.source_halts,
    `NFCS149.internal_halting_of_generated_two,
    `NFCS149.internal_halts_iff_generated_two]
  for declaration in declarations do
    unless (← getEnv).contains declaration do
      throwError "Missing audited declaration {declaration}"
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: expected {expected}, got {actual}"
