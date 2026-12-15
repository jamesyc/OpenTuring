module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedRigidity
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedPrefixBounds

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Semantics OpenTuring.Theory.I0.UltrapowerSemantics
  OpenTuring.Machine.PartialRun OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Order.OrdinalSample.Enumerates.unique,
  `OpenTuring.SetTheory.Order.OrdinalSample.enumerate_spec,
  `OpenTuring.SetTheory.Order.OrdinalSample.enumerate_prepends,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.frameContext_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.badPaths_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.badPaths_finite,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.markerSet_bit_fixed,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.firstSampleColorGraph_function,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.firstColors_of_ambient_homogeneous,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.supported_frame_valid,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_marker_paths_absent_in_class,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_sample_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_slice_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_main_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations.family_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations.family_typed,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations.initial_frame_context,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations.evaluated_rigid_and_bounded,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ReversedEvaluations.rigid_of_common_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_total,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_relation_unique,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.flag_domain_eq,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.Window.mixed_support_of_frames,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.main_frames_of_flags,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.main_bounded_flags_have_support,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.evaluated_domain_constant,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.domain_bound_of_common_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_main_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_main_support,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_prefix_domain_bound]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/- The two prepared marker exclusions suffice for the exact finite
support interface consumed by the three Cantorian clauses. No externally
standard cutoff or selected-graph equivariance is required. -/
example {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
    {cutoff : arithmeticTranslation.Model V} {sample placement : V}
    {truth : arithmeticTranslation.Model V → Prop}
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+6).val sample placement)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (window : SupportedWindow.Window top placement (2*(5*cutoff+6)))
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff (5*cutoff+6) (2*(5*cutoff+6)+5) truth)
    (absent : ∀ object : arithmeticTranslation.Model V, object < cutoff →
      znth placement (5*cutoff+6).val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
        placement object.val (2*(5*cutoff+6)+2).val ∧
      znth placement (5*cutoff+6).val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
        placement object.val (2*(5*cutoff+6)+1).val) :
    SupportedWindow.BoundedFlagsHaveSupport ladder top placement (2*(5*cutoff+6)) cutoff :=
  SupportedWindow.main_bounded_flags_have_support ladder top enumeration (SampleBounds.radius_ge_six cutoff)
    bounded proper window common absent
