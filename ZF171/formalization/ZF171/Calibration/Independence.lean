module

public import ZF171.Logic.CraigCalibration
public import ZF171.Calibration.TraceCompiler

/-! Ordinary PA verifies the compact-checker to O'Rear proof translation.
The calibrated theory of the ZF180 proof then yields negative unprovability
of the fixed membership-language sentence for ZF171. -/

@[expose] public section
namespace ZF171.Logic

open OpenTuring.Theory.ZF
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- A derivation in ordinary first-order PA of the closed proof-checker
comparison, covering proofs of every length in each PA model. -/
theorem checker_comparison : CraigCalibration.CheckerComparison := by
  apply Arithmetic.complete.{0}
  intro A _ _
  have semantic : A↓[ℒₒᵣ] ⊧ CraigCalibration.oldRefutation → A↓[ℒₒᵣ] ⊧ FFLArithmetic.refutation := by
    intro h
    have old := (CraigCalibration.oldRefutation_eval A).mp h
    exact CompactProof.refutation_of_compile (ORear.SevenHead.Calibration.compact_axiom_line (A := A)) old
  simpa [models_iff] using semantic

/-- A consistent ordinary ZF cannot prove nonhalting of the specified machine. -/
theorem negative_of_consistent (hcon : OpenTuring.Theory.ZF.Consistent) :
    ¬ OpenTuring.Theory.ZF.Provable (OpenTuring.Logic.Membership.Neg H171) :=
  CraigCalibration.negative_of_old_refutation
    (CraigCalibration.internalHalts_of_comparison checker_comparison) hcon

/-- The literal uploaded machine's halting sentence is independent in both
directions, under the ordinary ZF consistency and arithmetic soundness
hypotheses specified by the challenge. -/
theorem independence : IndependenceGoal :=
  CraigCalibration.independence_of_checker_comparison checker_comparison

end ZF171.Logic
