module

import Lean
import Solution
import NFCS149.CalibrationAudit
import NFCS149.NonhaltingAudit
import NFCS149.PositiveUnprovabilityAudit
import NFCS149.ModelAudit
import NFCS149.InternalNumericalAudit
import NFCS149.IndependenceReductionAudit
import NFCS149.IndependenceAudit

/-! This audit fails on any kernel axiom outside the explicit three-name list.
The audited claims include unbounded register arithmetic, controller wiring,
source scheduling, both NF+CS interpretations, the constructed finite bank,
and the final independence theorems. -/

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let declarations : List Name := [
    `NFCS149.hardware_chains_check,
    `NFCS149.selector_rows,
    `NFCS149.arithmetic_core_rows,
    `NFCS149.success_handoff_rows,
    `NFCS149.zero_handoff_rows,
    `NFCS149.hardware_full_check_rejected,
    `NFCS149.increment_selector,
    `NFCS149.decrement_selector,
    `NFCS149.bubble_return,
    `NFCS149.copy_shift_return,
    `NFCS149.zero_return,
    `OpenTuring.Calculus.Applicative.Tester.equation_iff,
    `OpenTuring.Calculus.Applicative.Tester.law_iff,
    `NFCS149.Interpretation.Diagonal.TermInterpretation.row_equation_iff,
    `OpenTuring.Calculus.Applicative.separates_replace_diagonal,

    `NFCS149.terminal_iff,
    `NFCS149.terminal_action,
    `NFCS149.halts_iff_reaches,
    `NFCS149.packed_agrees,
    `NFCS149.packed_canonical,
    `NFCS149.packed_boot,
    `NFCS149.native_boot,
    `NFCS149.no_halt_through_boot,
    `NFCS149.verified_prefix,
    `NFCS149.verified_source_search,
    `NFCS149.verified_calibration,
    `NFCS149.verified_nonhalting,
    `NFCS149.verified_positive_unprovability,
    `NFCS149.verified_internal_calibration,
    `NFCS149.verified_consistency_calibration,
    `NFCS149.verified_refutation_calibration,
    `NFCS149.verified_negative_unprovability,
    `NFCS149.verified_independence,
    `NFCS149.verified_consistent_extensions,
    `NFCS149.arithmeticHalting_isSigmaOne,
    `NFCS149.arithmeticHalting_standard,
    `NFCS149.haltingSentence_in_nf,
    `NFCS149.not_derives_halting,
    `NFCS149.consistent_with_nonhalting,
    `NFCS149.ModelPostfix.row_continuation,
    `NFCS149.ModelRows.batch_loop,
    `NFCS149.ModelCompare.compare,
    `NFCS149.ModelWord.refill,
    `NFCS149.ModelCommand.pop,
    `NFCS149.ModelCommand.compare,
    `NFCS149.ModelCommand.emit,
    `NFCS149.ModelCommand.pop_halts,
    `NFCS149.Controller.Model.route_sound,
    `NFCS149.Controller.Model.segmentSimulation,
    `NFCS149.Controller.Model.halts_iff,
    `NFCS149.ModelPhysicalStartup.internal_halts_iff_epoch,
    `NFCS149.internal_halts_iff_source,
    `NFCS149.internal_generated_two_of_halting,
    `NFCS149.internal_halting_of_generated_two,
    `NFCS149.internal_halts_iff_generated_two,
    `NFCS149.internal_halting_of_core_refutation,
    `NFCS149.internal_halting_of_readback_refutation,
    `NFCS149.ArithmeticCompanion.consistent,
    `NFCS149.ArithmeticCompanion.absorbs_nonhalting,
    `NFCS149.ArithmeticCompanion.sentence_eval,
    `NFCS149.ArithmeticCompanion.internal_refutation_to_wk,
    `NFCS149.halts_iff_generated_two,
    `NFCS149.nonhalting_of_consistent,
    `NFCS149.refutation_of_halting,
    `NFCS149.Interpretation.zf_model_of_nonhalting,
    `NFCS149.Interpretation.zf_consistent_of_nonhalting,
    `NFCS149.RegisterCompare.compare,
    `NFCS149.RegisterCommand.command_walk,
    `NFCS149.RegisterCommand.command_halts,
    `NFCS149.RegisterPlan.plan_walk,
    `NFCS149.RegisterPlan.plan_halts,
    `NFCS149.RegisterPlan.epoch_walk,
    `NFCS149.RegisterEpoch.simulation,
    `NFCS149.RegisterEpoch.scheduler_halts_iff,
    `OpenTuring.Search.ProofCommands.plan_hit_append,
    `OpenTuring.Search.ProofCommands.plan_exhausts,
    `OpenTuring.Machine.Binary.Terminal.PackedAgreement.step,
    `OpenTuring.Machine.Binary.Terminal.PackedAgreement.replay,
    `OpenTuring.Machine.Binary.Terminal.PackedAgreement.prefix_not_halted,
    `OpenTuring.Theory.NF.comprehensionSchema_stratified,
    `OpenTuring.Theory.NF.setModel_iff_assignmentValid,
    `OpenTuring.SetTheory.Cantorian.eval_axiomSentence,
    `OpenTuring.Theory.NF.csModel_iff_assignmentValid,
    `OpenTuring.Theory.NF.CSModel.consistent,
    `OpenTuring.Theory.NF.SetModel.stronglyCantorian_implies_cantorian,
    `OpenTuring.Theory.NF.CSModel.cantorian_iff_stronglyCantorian,
    `OpenTuring.Encoding.Postfix.run_frame,
    `OpenTuring.Encoding.Postfix.run_map,
    `OpenTuring.Calculus.Detachment.Derived.sound,
    `OpenTuring.Calculus.Detachment.Safe.mp,
    `OpenTuring.Calculus.BinaryImplication.holds_atom,
    `OpenTuring.Calculus.BinaryImplication.holds_imp,
    `OpenTuring.Calculus.BinaryImplication.Shape.imp_inv,
    `NFCS149.Calculus.literal_rows,
    `NFCS149.Calculus.literal_framed,
    `NFCS149.Calculus.literal_substitution,
    `NFCS149.Calculus.literal_character_count,
    `NFCS149.Calculus.last_row_comparison_misses,
    `NFCS149.Calculus.rel_refl,
    `NFCS149.Calculus.rel_symm,
    `NFCS149.Calculus.rel_trans,
    `NFCS149.Calculus.rel_apply,
    `NFCS149.Calculus.generated_sound,
    `NFCS149.Calculus.generated_ne_two,
    `NFCS149.Calculus.generated_ne_one,
    `NFCS149.Calculus.generated_ne_three,
    `NFCS149.Calculus.generated_shape,
    `NFCS149.Calculus.safe_mp,
    `NFCS149.Calculus.safe_two_iff,
    `OpenTuring.Search.ProofCommands.compile,
    `OpenTuring.Search.ProofCommands.good_run,
    `OpenTuring.Search.ProofCommands.compiled_detects,
    `NFCS149.Commands.derivation_iff,
    `NFCS149.Commands.source_compile,
    `NFCS149.Commands.source_preserves,
    `NFCS149.Commands.source_hit_sound,
    `NFCS149.Commands.source_detection_iff,
    `NFCS149.Commands.generated_list_length,
    `NFCS149.Commands.emit_stack_length,
    `NFCS149.Arithmetic.increment,
    `NFCS149.Arithmetic.decrement_positive,
    `NFCS149.Arithmetic.decrement_zero,
    `NFCS149.Arithmetic.increment_store,
    `NFCS149.Arithmetic.decrement_positive_store,
    `NFCS149.Arithmetic.decrement_zero_store,
    `NFCS149.Installation.install_W,
    `NFCS149.PhysicalStartup.blank_to_cold,
    `NFCS149.PhysicalStartup.blank_to_first_word,
    `NFCS149.PhysicalStartup.blank_to_installed,
    `NFCS149.PhysicalStartup.blank_to_epoch,
    `NFCS149.PhysicalStartup.halts_iff_epoch,
    `NFCS149.Controller.Prefix.forwardSimulation,
    `NFCS149.NativeStartup.cold_to_first_word_ghost_one,
    `NFCS149.InstalledStartup.installed_to_epoch,
    `NFCS149.Controller.all_checked,
    `NFCS149.Controller.segmentAt_checked,
    `NFCS149.Controller.Certificate.site_checked,
    `NFCS149.Controller.Certificate.wiring,
    `NFCS149.Controller.Certificate.cold_route_checked,
    `NFCS149.Controller.Wiring.decoderSoundness,
    `NFCS149.Controller.Wiring.segmentSimulation,
    `NFCS149.Controller.Wiring.haltsFrom_iff,
    `NFCS149.Scheduler.detection_iff,
    `NFCS149.ColdStack.borrowed_stack,
    `NFCS149.ColdStack.drain_no_detection,
    `NFCS149.ColdStack.drain_final,
    `NFCS149.Interpretation.generated_ne_two_of_consistent,
    `NFCS149.Interpretation.refutation_of_generated_two,
    `OpenTuring.Theory.NF.SetModel.universal_not_finite,
    `OpenTuring.Theory.NF.SetModel.extensionalChart_exists,
    `OpenTuring.Theory.NF.withCS_consistent_iff_model,
    `OpenTuring.Search.ProofCommands.epoch_contains,
    `OpenTuring.Search.ProofCommands.not_hit_pops_feed,
    `OpenTuring.RegisterMachine.support_step,
    `OpenTuring.RegisterMachine.Instruction.checkSupport_sound]
  for decl in declarations do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    let actual ← collectAxioms decl
    let unexpected := actual.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "Unapproved axiom dependency in {decl}: {unexpected}"

#print axioms NFCS149.terminal_iff
#print axioms NFCS149.terminal_action
#print axioms NFCS149.halts_iff_reaches
#print axioms NFCS149.packed_agrees
#print axioms NFCS149.packed_canonical
#print axioms NFCS149.packed_boot
#print axioms NFCS149.native_boot
#print axioms NFCS149.no_halt_through_boot
#print axioms NFCS149.verified_prefix
#print axioms NFCS149.verified_source_search
#print axioms NFCS149.verified_positive_unprovability
#print axioms NFCS149.verified_internal_calibration
#print axioms NFCS149.arithmeticHalting_isSigmaOne
#print axioms NFCS149.arithmeticHalting_standard
#print axioms NFCS149.haltingSentence_in_nf
#print axioms NFCS149.not_derives_halting
#print axioms NFCS149.consistent_with_nonhalting
#print axioms NFCS149.ModelPostfix.row_continuation
#print axioms NFCS149.ModelRows.batch_loop
#print axioms NFCS149.ModelCompare.compare
#print axioms NFCS149.ModelWord.refill
#print axioms NFCS149.ModelCommand.pop
#print axioms NFCS149.ModelCommand.compare
#print axioms NFCS149.ModelCommand.emit
#print axioms NFCS149.ModelCommand.pop_halts
#print axioms NFCS149.Controller.Model.route_sound
#print axioms NFCS149.Controller.Model.segmentSimulation
#print axioms NFCS149.Controller.Model.halts_iff
#print axioms NFCS149.ModelPhysicalStartup.internal_halts_iff_epoch
#print axioms NFCS149.internal_halts_iff_source
#print axioms NFCS149.internal_generated_two_of_halting
#print axioms NFCS149.internal_halting_of_generated_two
#print axioms NFCS149.internal_halts_iff_generated_two
#print axioms OpenTuring.Machine.Binary.Terminal.PackedAgreement.step
#print axioms OpenTuring.Machine.Binary.Terminal.PackedAgreement.replay
#print axioms OpenTuring.Machine.Binary.Terminal.PackedAgreement.prefix_not_halted
#print axioms OpenTuring.Theory.NF.comprehensionSchema_stratified
#print axioms OpenTuring.Theory.NF.setModel_iff_assignmentValid
#print axioms OpenTuring.SetTheory.Cantorian.eval_axiomSentence
#print axioms OpenTuring.Theory.NF.csModel_iff_assignmentValid
#print axioms OpenTuring.Theory.NF.CSModel.consistent
#print axioms OpenTuring.Theory.NF.SetModel.stronglyCantorian_implies_cantorian
#print axioms OpenTuring.Theory.NF.CSModel.cantorian_iff_stronglyCantorian
#print axioms OpenTuring.Encoding.Postfix.run_frame
#print axioms OpenTuring.Encoding.Postfix.run_map
#print axioms OpenTuring.Calculus.Detachment.Derived.sound
#print axioms OpenTuring.Calculus.Detachment.Safe.mp
#print axioms OpenTuring.Calculus.BinaryImplication.holds_atom
#print axioms OpenTuring.Calculus.BinaryImplication.holds_imp
#print axioms OpenTuring.Calculus.BinaryImplication.Shape.imp_inv
#print axioms NFCS149.Calculus.literal_rows
#print axioms NFCS149.Calculus.literal_framed
#print axioms NFCS149.Calculus.literal_substitution
#print axioms NFCS149.Calculus.literal_character_count
#print axioms NFCS149.Calculus.last_row_comparison_misses
#print axioms NFCS149.Calculus.rel_refl
#print axioms NFCS149.Calculus.rel_symm
#print axioms NFCS149.Calculus.rel_trans
#print axioms NFCS149.Calculus.rel_apply
#print axioms NFCS149.Calculus.generated_sound
#print axioms NFCS149.Calculus.generated_ne_two
#print axioms NFCS149.Calculus.generated_ne_one
#print axioms NFCS149.Calculus.generated_ne_three
#print axioms NFCS149.Calculus.generated_shape
#print axioms NFCS149.Calculus.safe_mp
#print axioms NFCS149.Calculus.safe_two_iff
#print axioms OpenTuring.Search.ProofCommands.compile
#print axioms OpenTuring.Search.ProofCommands.good_run
#print axioms OpenTuring.Search.ProofCommands.compiled_detects
#print axioms NFCS149.Commands.derivation_iff
#print axioms NFCS149.Commands.source_compile
#print axioms NFCS149.Commands.source_preserves
#print axioms NFCS149.Commands.source_hit_sound
#print axioms NFCS149.Commands.source_detection_iff
#print axioms NFCS149.Commands.generated_list_length
#print axioms NFCS149.Commands.emit_stack_length

#print axioms NFCS149.hardware_chains_check
#print axioms NFCS149.selector_rows
#print axioms NFCS149.arithmetic_core_rows
#print axioms NFCS149.success_handoff_rows
#print axioms NFCS149.zero_handoff_rows
#print axioms NFCS149.hardware_full_check_rejected
#print axioms NFCS149.increment_selector
#print axioms NFCS149.decrement_selector
#print axioms NFCS149.bubble_return
#print axioms NFCS149.copy_shift_return
#print axioms NFCS149.zero_return
#print axioms OpenTuring.Calculus.Applicative.Tester.equation_iff
#print axioms OpenTuring.Calculus.Applicative.Tester.law_iff
#print axioms NFCS149.Interpretation.Diagonal.TermInterpretation.row_equation_iff
#print axioms OpenTuring.Calculus.Applicative.separates_replace_diagonal

#print axioms NFCS149.Arithmetic.increment
#print axioms NFCS149.Arithmetic.decrement_positive
#print axioms NFCS149.Arithmetic.decrement_zero
#print axioms NFCS149.Arithmetic.increment_store
#print axioms NFCS149.Arithmetic.decrement_positive_store
#print axioms NFCS149.Arithmetic.decrement_zero_store
#print axioms NFCS149.Installation.install_W
#print axioms NFCS149.Controller.all_checked
#print axioms NFCS149.Controller.segmentAt_checked
#print axioms NFCS149.Controller.Certificate.site_checked
#print axioms NFCS149.Controller.Certificate.wiring
#print axioms NFCS149.Controller.Certificate.cold_route_checked
#print axioms NFCS149.Controller.Wiring.decoderSoundness
#print axioms NFCS149.Controller.Wiring.segmentSimulation
#print axioms NFCS149.Controller.Wiring.haltsFrom_iff
#print axioms NFCS149.Scheduler.detection_iff
#print axioms NFCS149.ColdStack.borrowed_stack
#print axioms NFCS149.ColdStack.drain_no_detection
#print axioms NFCS149.ColdStack.drain_final
#print axioms NFCS149.Interpretation.generated_ne_two_of_consistent
#print axioms NFCS149.Interpretation.refutation_of_generated_two
#print axioms OpenTuring.Theory.NF.SetModel.universal_not_finite
#print axioms OpenTuring.Theory.NF.SetModel.extensionalChart_exists
#print axioms OpenTuring.Theory.NF.withCS_consistent_iff_model
#print axioms OpenTuring.Search.ProofCommands.epoch_contains
#print axioms OpenTuring.Search.ProofCommands.not_hit_pops_feed
#print axioms OpenTuring.RegisterMachine.support_step
#print axioms OpenTuring.RegisterMachine.Instruction.checkSupport_sound

#print axioms NFCS149.PhysicalStartup.blank_to_cold
#print axioms NFCS149.PhysicalStartup.blank_to_first_word
#print axioms NFCS149.PhysicalStartup.blank_to_installed
#print axioms NFCS149.PhysicalStartup.blank_to_epoch
#print axioms NFCS149.PhysicalStartup.halts_iff_epoch
#print axioms NFCS149.Controller.Prefix.forwardSimulation
#print axioms NFCS149.NativeStartup.cold_to_first_word_ghost_one
#print axioms NFCS149.InstalledStartup.installed_to_epoch

#print axioms NFCS149.verified_calibration
#print axioms NFCS149.verified_nonhalting
#print axioms NFCS149.halts_iff_generated_two
#print axioms NFCS149.nonhalting_of_consistent
#print axioms NFCS149.refutation_of_halting
#print axioms NFCS149.RegisterCompare.compare
#print axioms NFCS149.RegisterCommand.command_walk
#print axioms NFCS149.RegisterCommand.command_halts
#print axioms NFCS149.RegisterPlan.plan_walk
#print axioms NFCS149.RegisterPlan.plan_halts
#print axioms NFCS149.RegisterPlan.epoch_walk
#print axioms NFCS149.RegisterEpoch.simulation
#print axioms NFCS149.RegisterEpoch.scheduler_halts_iff
#print axioms OpenTuring.Search.ProofCommands.plan_hit_append
#print axioms OpenTuring.Search.ProofCommands.plan_exhausts

#print axioms NFCS149.Interpretation.zf_model_of_nonhalting
#print axioms NFCS149.Interpretation.zf_consistent_of_nonhalting

#print axioms NFCS149.Interpretation.InternalNumerical.model_generated_two_of_core_refutation
#print axioms NFCS149.Interpretation.InternalNumerical.model_generated_two_of_readback_refutation
#print axioms NFCS149.internal_halting_of_core_refutation
#print axioms NFCS149.internal_halting_of_readback_refutation

#print axioms NFCS149.ArithmeticCompanion.internal_refutation_to_wk
#print axioms NFCS149.ArithmeticCompanion.absorbs_nonhalting

#print axioms OpenTuring.Theory.NFU.Foundation.FiniteBank.proves_bank
#print axioms NFCS149.sentence_of_finite_refutation
#print axioms NFCS149.sentence_of_companion_refutation
#print axioms NFCS149.halting_of_refutation
#print axioms NFCS149.nonhalting_iff_consistent
#print axioms NFCS149.halting_iff_refutable
#print axioms NFCS149.not_derives_nonhalting
#print axioms NFCS149.consistent_with_halting
#print axioms NFCS149.two_sided_independence
#print axioms NFCS149.consistent_extensions
#print axioms NFCS149.verified_consistency_calibration
#print axioms NFCS149.verified_refutation_calibration
#print axioms NFCS149.verified_negative_unprovability
#print axioms NFCS149.verified_independence
#print axioms NFCS149.verified_consistent_extensions
