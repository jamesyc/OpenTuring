module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedNamedAlignment

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
  OpenTuring.Theory.NFU.Foundation.FiniteBankTransfer OpenTuring.Theory.NFU.Syntax
  OpenTuring.Machine.PartialRun OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SquareRepresentation.SquareContext.OrderTypeWitness.increasing_inner,
  `OpenTuring.SquareRepresentation.SquareContext.LongHostedSamples.increasing_inner,
  `OpenTuring.SetTheory.Recursion.NaturalSequence.slice_defined,
  `OpenTuring.SetTheory.Recursion.NaturalSequence.slice_enumerates,
  `OpenTuring.SetTheory.Recursion.NaturalSequence.slice_agrees,
  `OpenTuring.SetTheory.Recursion.NaturalSequence.window_enumerates,
  `OpenTuring.SetTheory.Recursion.NaturalSequence.window_agrees,
  `OpenTuring.SetTheory.Recursion.NaturalWindows.shifted_tail_agree,
  `OpenTuring.SetTheory.Recursion.NaturalWindows.appended_agree,
  `OpenTuring.SetTheory.Order.OrdinalSample.Enumerates.concat,
  `OpenTuring.SetTheory.Order.OrdinalSample.enumerate_appends,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.truthSets_eq_of_homogeneous_windows,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.main_window_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_main_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_sample_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_slice_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_main_markers_absent,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prefix_window_truth,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors.prepared_prefix_placement,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.memberSet_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.namedIndex_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.named_indices_of_homogeneous_windows,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.window_of_enumeration,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.memberSet_eq_membersAt,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.prefix_members_eq_main,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.main_named_indices_of_admission,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow.prepared_named_indices_agree]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

/-- The shifted tail equality is enough to recover a genuine represented
window at an arbitrary internal natural center and arbitrary prefix length. -/
example {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {joined tail : V} {offset length radius center : arithmeticTranslation.Model V}
    (totalSize : lh joined = (offset+length).val) (tailSize : lh tail = length.val)
    (read : ∀ index : arithmeticTranslation.Model V, index < length →
      znth joined (offset+index).val = znth tail index.val)
    (space : radius ≤ center) (endpoint : center+radius < length) :
    NaturalWindows.Agree joined tail radius (offset+center) center :=
  NaturalWindows.shifted_tail_agree totalSize tailSize read space endpoint
