module
public import I0_387.Arithmetic.Calibration
public import I0_387.Compatibility.Independence
public import I0_387.Source.RankIndependence
public import OpenTuring.Theory.I0.Iteration.Consistency

/-! Consequences of the literal machine's calibrated proof search. -/
public section
namespace I0_387.Standalone
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank I0_387Native

theorem nonhalting_of_rank_consistency (h : Consistent rankChoiceTheory) : ¬blankHalts :=
  fun halted => Source.no_refutation_of_rank_consistency h
    (offsetBlankHalts_iff_refutation.mp (blankHalts_iff_offset.mp halted))

/-- Consistency of the published I₀ theory rules out an actual blank-tape halt. -/
theorem nonhalting_of_consistency (h : Consistent OpenTuring.Theory.I0.zfcI0) : ¬blankHalts :=
  nonhalting_of_rank_consistency (OpenTuring.Theory.I0.Iteration.rank_choice_consistency_of_i0 h)

theorem unprovable_of_rank_consistency (h : Consistent rankChoiceTheory) :
    rankChoiceTheory ⊬ ∼setHalting :=
  Source.RankModels.unprovable_negation (K_right pa_halts_iff_refutable) h

end I0_387.Standalone
