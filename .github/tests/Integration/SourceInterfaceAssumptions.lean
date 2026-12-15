module
import OTAxiomCheck
import OpenTuring.Encoding.Postfix
import OpenTuring.Calculus.BinaryImplication
import OpenTuring.Search.ProofCommands
import OpenTuring.Machine.Binary.Terminal.Packed
import OpenTuring.Theory.NF.CantorianSets
import OpenTuring.Theory.NF.FiniteCardinal.Chart
import OpenTuring.Theory.NF.CardinalDescentOperations
import OpenTuring.Theory.NF.PAInduction
import OpenTuring.Theory.NFU.Infinity
import OpenTuring.Theory.NFU.ApplicativeCantorian
import OpenTuring.Theory.NFU.GraphNaturals
import OpenTuring.Theory.NFU.FixedZF
import OpenTuring.Theory.NFU.ClassComprehension
import OpenTuring.Theory.NFU.RecurrentPatterns

/-! Exact Lean-axiom regression checks for finite source interfaces,
terminal replay, and the stratified membership theory. -/

run_cmd OTAxiomCheck.check .exact [] [
  `OpenTuring.Calculus.Detachment.Derived.sound,
  `OpenTuring.Calculus.Detachment.Safe.mp,
  `OpenTuring.SetTheory.Membership.Bijection.inverse,
  `OpenTuring.SetTheory.Cantorian.SingletonGraph.value]
run_cmd OTAxiomCheck.check .exact [`propext] [
  `OpenTuring.Encoding.Postfix.run_frame,
  `OpenTuring.Encoding.Postfix.run_map]
run_cmd OTAxiomCheck.check .exact [`Quot.sound] [`OpenTuring.Theory.NF.stratifiedAt_rename]
run_cmd OTAxiomCheck.check .exact [`propext, `Quot.sound] [
  `OpenTuring.Search.ProofCommands.compile,
  `OpenTuring.Search.ProofCommands.hit_sound,
  `OpenTuring.Search.ProofCommands.compiled_detects,
  `OpenTuring.Theory.NF.comprehension_closed,
  `OpenTuring.Theory.NF.setModel_iff_assignmentValid,
  `OpenTuring.Theory.NF.SetModel.inverseGraph_exists,
  `OpenTuring.Theory.NF.SetModel.cantorian_of_reverseBijection,
  `OpenTuring.Theory.NF.SetModel.stronglyCantorian_implies_cantorian]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Calculus.BinaryImplication.holds_mp,
  `OpenTuring.Machine.Binary.Terminal.PackedAgreement.steps,
  `OpenTuring.Machine.Binary.Terminal.PackedAgreement.replay,
  `OpenTuring.Machine.Binary.Terminal.PackedAgreement.prefix_not_halted,
  `OpenTuring.Theory.NF.csModel_iff_assignmentValid,
  `OpenTuring.Theory.NF.SetModel.generated_exists,
  `OpenTuring.Theory.NF.SetModel.finiteCardinal_exists,
  `OpenTuring.Theory.NF.SetModel.finite_subset,
  `OpenTuring.Theory.NF.SetModel.natural_remove,
  `OpenTuring.Theory.NF.SetModel.natural_disjoint,
  `OpenTuring.Theory.NF.SetModel.universe_shift_of_infinity,
  `OpenTuring.Theory.NF.SetModel.extensionalChart_of_homogeneousPair,
  `OpenTuring.Theory.NF.SetModel.extensionalChart_of_infinity,
  `OpenTuring.Theory.NF.SetModel.universal_not_finite,
  `OpenTuring.Theory.NF.SetModel.extensionalChart_exists,
  `OpenTuring.Theory.NF.SetModel.naturalSystem_exists,
  `OpenTuring.Theory.NF.NaturalSystem.iteration_oneStep,
  `OpenTuring.Theory.NF.NaturalSystem.recurse_defined,
  `OpenTuring.Theory.NF.NaturalSystem.operationLaws,
  `OpenTuring.Theory.NF.NaturalSystem.paModel,
  `OpenTuring.Theory.NFU.FunctionModel.doubleSingleton_function_bound,
  `OpenTuring.Theory.NFU.SetModel.doubleSingleton_power_bound,
  `OpenTuring.Theory.NFU.SetModel.terminal_tower_of_not_infinity,
  `OpenTuring.Theory.NFU.applicative_infinity,
  `OpenTuring.Theory.NFU.applicative_cantorian,
  `OpenTuring.Theory.NF.SingletonGraphs.cycle_strongCantorian,
  `OpenTuring.Theory.NFU.SetModel.periodic_function_defined,
  `OpenTuring.Theory.NFU.SetModel.graph_stable_fixed,
  `OpenTuring.Theory.NFU.SetModel.graph_extend_root,
  `OpenTuring.Theory.NFU.SetModel.graphNaturals_exists,
  `OpenTuring.Theory.NFU.SetModel.fixedInfinity_of_adjunctionInfinity,
  `OpenTuring.Theory.NFU.SetModel.graphRank_initial,
  `OpenTuring.Theory.NFU.SetModel.graph_projection,
  `OpenTuring.Theory.NFU.SetModel.fixed_formula_trace,
  `OpenTuring.Theory.NFU.SetModel.fixed_replacement,
  `OpenTuring.Theory.NFU.SetModel.fixed_zf,
  `OpenTuring.Theory.NFU.SetModel.graph_class_representation_of_definable,
  `OpenTuring.Theory.NFU.SetModel.fixed_class_comprehension,
  `OpenTuring.Theory.NFU.SetModel.fixedSquareContext,
  `OpenTuring.Theory.NFU.SetModel.coherent_recurrent_pattern,
  `OpenTuring.Theory.NFU.SetModel.coherent_recurrent_class,
  `OpenTuring.SquareRepresentation.SquareContext.recurrent_patterns_on_family,
  `OpenTuring.Theory.NF.SetModel.powerset_not_injects_singletons,
  `OpenTuring.Theory.NF.SetModel.singletons_powerset_exchange,
  `OpenTuring.Theory.NF.SetModel.cardinalDescentOperations,
  `OpenTuring.SetTheory.Cantorian.eval_axiomSentence,
  `OpenTuring.SetTheory.Cantorian.assignmentValid_withAxiom_iff]
