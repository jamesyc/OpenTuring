module

public import NFCS149.ModelPlanExecution
public import NFCS149.ModelSourceSafety
public import OpenTuring.Search.Arithmetic.CantorEpochs
public import OpenTuring.Arithmetic.Model.FinitePropagation

/-! Complete calibration of the literal machine with the independent internal
numerical proof predicate. Both proof books and machine histories range over
the whole PA model. The reverse direction uses the actual residual recurrence.
-/

@[expose] public section
namespace NFCS149.ModelCompleteness

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.ModelCompiler

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

def UniformWord (word : A) : Prop := ∀ top parameter cache stack,
  stack ≠ zeroA A → Halts hPA (ready top parameter cache stack word)

include hPA

theorem large_word (proof : ModelProofs.Generated (ofNatA A 2)) :
    ∃ word, leA A (ofNatA A 3) word ∧ UniformWord hPA word := by
  obtain ⟨word, compiled⟩ := halting_word hPA proof
  refine ⟨emitWord (ofNatA A 1) (zeroA A) word, ?_, ?_⟩
  · simpa only [emitWord, pa_ofNat_succ, pa_ofNat_zero] using
      pa_left_le_pairC hPA (ofNatA A 3) (pairC A (zeroA A) word)
  · intro top parameter cache stack nonzero
    apply emit hPA top parameter cache stack (ofNatA A 1) (zeroA A) word nonzero
    apply compiled
    exact ModelRows.output_tail_nonzero hPA _ _ _ _ _ (ModelRows.pair_nonzero hPA top nonzero)

theorem synchronized_halts {word : A} (compiled : UniformWord hPA word)
    (bottom parameter : A) (bottomNe : bottom ≠ zeroA A) :
    Halts hPA (ModelPlan.epoch bottom parameter
      (pairC A (addA A word (ofNatA A 3)) (pairC A (zeroA A) word))) := by
  have same : emitWord (succA A word) (zeroA A) word =
      pairC A (addA A word (ofNatA A 3)) (pairC A (zeroA A) word) := by
    simp only [emitWord, pa_ofNat_succ, pa_ofNat_zero,
      (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
  rw [ModelPlan.epoch, ← same]
  apply emit hPA (zeroA A) parameter (zeroA A) (pairC A bottom (zeroA A))
    (succA A word) (zeroA A) word (ModelPlan.bottom_nonzero hPA bottomNe)
  apply compiled
  exact ModelRows.output_tail_nonzero hPA _ _ _ _ _
    (ModelRows.pair_nonzero hPA (zeroA A) (ModelPlan.bottom_nonzero hPA bottomNe))

def EpochHalts (index word : A) : Prop :=
  ∀ parameter, Halts hPA (ModelPlan.epoch (addA A index (ofNatA A 3)) parameter word)

theorem epochHalts_defined : Definable2 A (EpochHalts hPA) := by
  apply FiniteDefinable.all
  exact (halts_defined hPA).comp
    (ready_defined hPA (.const (zeroA A)) (.proj 2) (.const (zeroA A))
      ((pa_definableFun2_pairC hPA).app₂
        (definable_add.app₂ (.proj 0) (.const (ofNatA A 3))) (.const (zeroA A))) (.proj 1))

theorem clock_nonzero (index : A) : addA A index (ofNatA A 3) ≠ zeroA A := by
  intro equal
  have impossible := (pa_add_eq_zero_iff hPA).mp equal |>.2
  exact (basicLaws_of_model hPA).succ_ne_zero _ impossible

theorem initial_epoch : initialSource (A := A) = ModelPlan.epoch (ofNatA A 3) (zeroA A) (ofNatA A 2) := by
  have numerical : cPairA Nat 0 3 = 6 := by simp [cPairA, triA, divA_nat]
  have pairing : pairC A (ofNatA A 3) (zeroA A) = ofNatA A 6 := by
    simpa only [pairC, pa_ofNat_zero, numerical] using BinaryHistory.pa_ofNat_cPair hPA 0 3
  simp only [initialSource, ModelPlan.epoch, ready, pairing]

/-- Internal proof compilation is found by the literal sequence of epochs. -/
theorem source_halts (proof : ModelProofs.Generated (ofNatA A 2)) :
    Halts hPA (initialSource (A := A)) := by
  obtain ⟨word, large, compiled⟩ := large_word hPA proof
  let target := pairC A (addA A word (ofNatA A 3)) (pairC A (zeroA A) word)
  let index := subA A target (ofNatA A 2)
  obtain ⟨cursor, defined, initial, tick⟩ :=
    OpenTuring.Search.Arithmetic.CantorEpochs.cursor_exists hPA (ModelPlan.residual_defined hPA) target
  have synchronized : cursor index = target :=
    OpenTuring.Search.Arithmetic.CantorEpochs.synchronize hPA defined
      (ModelPlan.residual_bounded hPA) (ModelPlan.residual_exhausted hPA)
      target word initial tick large (pa_le_refl hPA target)
  have indexBound : leA A index target := by
    let : Fact (A ⊨ PA) := ⟨hPA⟩
    exact (show (⟨target⟩ : OrderedCarrier A)-2 ≤ ⟨target⟩ from tsub_le_self)
  have last : EpochHalts hPA index (cursor index) := by
    rw [synchronized]
    intro parameter
    exact synchronized_halts hPA compiled _ parameter (clock_nonzero hPA index)
  have first := FinitePropagation.backward hPA (epochHalts_defined hPA) defined index
    (fun i below later => by
      intro parameter
      obtain ⟨nextParameter, advance⟩ := ModelPlan.epoch_step hPA
        (addA A i (ofNatA A 3)) parameter (cursor i) (clock_nonzero hPA i)
      apply advance
      have atNext := later nextParameter
      simpa only [pa_succ_add hPA, tick i (pa_lt_of_lt_of_le hPA below indexBound)] using atNext)
    last
  have atStart := first (zeroA A)
  rw [initial_epoch hPA]
  simpa only [initial, pa_zero_add hPA] using atStart

end NFCS149.ModelCompleteness

namespace NFCS149
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory

theorem internal_halting_of_generated_two {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    (proof : ModelProofs.Generated (ofNatA A 2)) : A ⊨ sigma1Halts machine :=
  (internal_halts_iff_source hPA).mpr (ModelCompleteness.source_halts hPA proof)

/-- Literal-machine halting and numerical derivability agree inside every
PA model, without restricting either history to standard lengths. -/
theorem internal_halts_iff_generated_two {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :
    (A ⊨ sigma1Halts machine) ↔ ModelProofs.Generated (ofNatA A 2) :=
  ⟨internal_generated_two_of_halting hPA, internal_halting_of_generated_two hPA⟩

end NFCS149
