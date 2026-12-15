module

public import NFCS149.ModelCompiler.Proofs
public import OpenTuring.Search.Arithmetic.ModelCommandPlans.Bounds

/-! Exact internal stack counts and drainage for the source epoch planner. -/

@[expose] public section
namespace NFCS149.ModelPlan

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.ModelCompiler

variable {A : Type} [L_arith.Structure A]

noncomputable def gain (rank : A) : A := addA A (mulA A (ofNatA A 7) rank) (ofNatA A 7)

theorem gain_defined : DefinableFun1 A gain :=
  definable_add.app₂ (definable_mul.app₂ (.const (ofNatA A 7)) (.proj 0)) (.const (ofNatA A 7))

variable (hPA : A ⊨ PA)
include hPA

theorem gain_growth (rank : A) : leA A (succA A rank) (gain rank) := by
  let : Fact (A ⊨ PA) := ⟨hPA⟩
  refine ⟨addA A (mulA A (ofNatA A 6) rank) (ofNatA A 6), ?_⟩
  have equation : ((⟨rank⟩ : OrderedCarrier A)+1)+(6*⟨rank⟩+6) = 7*⟨rank⟩+7 := by ring
  have raw := congrArg OrderedCarrier.raw equation
  change addA A (addA A rank (ofNatA A 1))
    (addA A (mulA A (ofNatA A 6) rank) (ofNatA A 6)) = gain rank at raw
  simpa only [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
    (basicLaws_of_model hPA).add_zero] using raw

theorem bottom_nonzero {bottom : A} (positive : bottom ≠ zeroA A) :
    pairC A bottom (zeroA A) ≠ zeroA A := by
  intro equal
  have same := congrArg (fstC A) equal
  rw [pa_fstC_pairC hPA, pa_fstC_zero hPA] at same
  exact positive same

theorem waiting_defined {k : Nat} {top parameter cache stack word : (Fin k → A) → A}
    (dt : FiniteDefinableFunction L_arith A top)
    (dp : FiniteDefinableFunction L_arith A parameter)
    (dc : FiniteDefinableFunction L_arith A cache)
    (ds : FiniteDefinableFunction L_arith A stack)
    (dw : FiniteDefinableFunction L_arith A word) :
    FiniteDefinableFunction L_arith A (fun xs =>
      waiting (top xs) (parameter xs) (cache xs) (stack xs) (word xs)) :=
  ModelSource.code_defined hPA (.const (zeroA A)) dt dp dc ds dw

/-- The zero word performs every remaining pop, including the actual bottom
marker, with an internal number of source iterations. -/
theorem zero_drain (bottom : A) (bottomNe : bottom ≠ zeroA A) (length : A)
    (top parameter cache stack : A) (sized : Extension length stack (pairC A bottom (zeroA A))) :
    Continues hPA (ready top parameter cache stack (zeroA A))
      (waiting top parameter bottom (zeroA A) (zeroA A)) := by
  have dp : Definable1 A (fun length => ∀ top parameter cache stack,
      Extension length stack (pairC A bottom (zeroA A)) →
      Continues hPA (ready top parameter cache stack (zeroA A))
        (waiting top parameter bottom (zeroA A) (zeroA A))) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.imp (extension_defined hPA (.proj 0) (.proj 4)
      (.const (pairC A bottom (zeroA A))))
    exact continues_defined hPA
      (ready_defined hPA (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.const (zeroA A)))
      (waiting_defined hPA (.proj 1) (.proj 2) (.const bottom)
        (.const (zeroA A)) (.const (zeroA A)))
  have all : ∀ length, ∀ top parameter cache stack,
      Extension length stack (pairC A bottom (zeroA A)) →
      Continues hPA (ready top parameter cache stack (zeroA A))
        (waiting top parameter bottom (zeroA A) (zeroA A)) := by
    refine Definable1.induction hPA dp ?_ ?_
    · intro top parameter cache stack sized
      have equal := (Iteration.zero_iff hPA).mp sized
      subst stack
      have run := command hPA top parameter cache (pairC A bottom (zeroA A)) (zeroA A)
      simpa only [ModelSource.command, pa_fstC_zero hPA, pa_sndC_zero hPA,
        pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero,
        ite_true, waiting] using run
    · intro length ih top parameter cache stack sized
      have rest := extension_tail hPA sized
      have restNe := extension_nonzero hPA (bottom_nonzero hPA bottomNe) rest
      have run := pop hPA top parameter cache stack (zeroA A) (zeroA A) restNe
      simp only [popWord, pa_pairC_zero hPA, (basicLaws_of_model hPA).add_zero] at run
      exact run.trans hPA (ih top parameter (fstC A stack) (sndC A stack) rest)
  exact all length top parameter cache stack sized

theorem emitted_length (parameter rank cache top stack length bottom : A)
    (sized : Extension length stack (pairC A bottom (zeroA A))) :
    Extension (addA A length (gain rank))
      (sndC A (ModelRows.output hPA parameter rank (succA A cache)
        (ModelCalculus.header cache) (pairC A top stack)))
      (pairC A bottom (zeroA A)) := by
  have generated := ModelRows.output_extension hPA parameter rank (succA A cache)
    (ModelCalculus.header cache) (pairC A top stack)
  have saved := extension_cons hPA (ModelCalculus.header cache) (extension_cons hPA top sized)
  have combined := extension_trans hPA generated saved
  have counts : addA A (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6))
      (succA A (succA A length)) = succA A (addA A length (gain rank)) := by
    rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ,
      pa_add_comm hPA (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6)) length]
    simp only [gain, show ofNatA A 7 = succA A (ofNatA A 6) from rfl,
      (basicLaws_of_model hPA).add_succ]
  rw [counts] at combined
  exact extension_tail hPA combined

end NFCS149.ModelPlan
