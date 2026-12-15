module

public import NFCS149.ModelPlanStack

/-! Every internal counter plan is realized by the actual source loop,
including its final bottom pop and refill. -/

@[expose] public section
namespace NFCS149.ModelPlan

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.Calculus.BinaryImplication.Model
open OpenTuring.Search.ProofCommands.ModelPlans
open NFCS149.ModelCompiler

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

noncomputable abbrev remaining (height word : A) : A := remainder hPA gain_defined height word

def Completes (bottom word : A) : Prop :=
  ∀ length top parameter cache stack,
    Extension length stack (pairC A bottom (zeroA A)) →
    ∃ lastTop lastParameter,
      Continues hPA (ready top parameter cache stack word)
        (waiting lastTop lastParameter bottom (zeroA A) (remaining hPA (succA A length) word))

include hPA

theorem completes_defined (bottom : A) : Definable1 A (Completes hPA bottom) := by
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.imp (extension_defined hPA (.proj 1) (.proj 5)
    (.const (pairC A bottom (zeroA A))))
  apply FiniteDefinable.ex
  apply FiniteDefinable.ex
  exact continues_defined hPA
    (ready_defined hPA (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 0))
    (waiting_defined hPA (.proj 6) (.proj 7) (.const bottom) (.const (zeroA A))
      ((remainder_defined hPA gain_defined).app₂ (definable_succ.comp (.proj 1)) (.proj 0)))

theorem command_pops (top parameter cache stack word : A)
    (pop : fstC A word = zeroA A ∨ fstC A word = ofNatA A 1) :
    ∃ nextTop nextParameter, Continues hPA (ready top parameter cache stack word)
      (waiting nextTop nextParameter (fstC A stack) (sndC A stack) (unread word)) := by
  classical
  have first := command hPA top parameter cache stack word
  rcases pop with zero | one
  · refine ⟨top, addA A parameter (fstC A (sndC A word)), ?_⟩
    simpa only [ModelSource.command, zero, ite_true, unread, waiting] using first
  · have notZero : fstC A word ≠ zeroA A := by
      rw [one]
      exact (basicLaws_of_model hPA).succ_ne_zero _
    refine ⟨if cache = ModelCompare.implication top (addA A parameter (fstC A (sndC A word)))
        then addA A parameter (fstC A (sndC A word)) else zeroA A, zeroA A, ?_⟩
    rw [ModelSource.command, ite_eq_right notZero, ite_eq_left one] at first
    exact first

theorem command_emits (top parameter cache stack word : A)
    (emit : ¬(fstC A word = zeroA A ∨ fstC A word = ofNatA A 1)) (nonzero : stack ≠ zeroA A) :
    let rank := subA A (subA A (fstC A word) (ofNatA A 1)) (ofNatA A 1)
    let output := ModelRows.output hPA (addA A parameter (fstC A (sndC A word))) rank
      (succA A cache) (ModelCalculus.header cache) (pairC A top stack)
    Continues hPA (ready top parameter cache stack word)
      (ready (zeroA A) (zeroA A) (fstC A output) (sndC A output) (unread word)) := by
  classical
  have first := command hPA top parameter cache stack word
  have zero : fstC A word ≠ zeroA A := fun h => emit (Or.inl h)
  have one : fstC A word ≠ ofNatA A 1 := fun h => emit (Or.inr h)
  simp only [ModelSource.command, zero, one, ite_false] at first
  exact first.trans hPA (resume hPA _ _ _ _ _
    (ModelRows.output_tail_nonzero hPA _ _ _ _ _ (ModelRows.pair_nonzero hPA top nonzero)))

theorem complete (bottom : A) (bottomNe : bottom ≠ zeroA A) (word : A) :
    Completes hPA bottom word := by
  have all : ∀ word, Completes hPA bottom word := by
    refine pa_strong_induction hPA (completes_defined hPA bottom) ?_
    intro word ih length top parameter cache stack sized
    by_cases wordNe : word = zeroA A
    · subst word
      refine ⟨top, parameter, ?_⟩
      rw [remaining, remainder_stopped hPA gain_defined (Or.inr rfl)]
      exact zero_drain hPA bottom bottomNe length top parameter cache stack sized
    classical
    by_cases pop : fstC A word = zeroA A ∨ fstC A word = ofNatA A 1
    · obtain ⟨nextTop, nextParameter, first⟩ := command_pops hPA top parameter cache stack word pop
      have residual : remaining hPA (succA A length) word =
          remaining hPA length (unread word) := by
        rw [remaining, remainder_running hPA gain_defined
          ((basicLaws_of_model hPA).succ_ne_zero _) wordNe,
          heightAfter, ite_eq_left pop, pa_sub_succ_one hPA]
      rcases pa_cases hPA length with rfl | ⟨length, rfl⟩
      · have same := (Iteration.zero_iff hPA).mp sized
        subst stack
        refine ⟨nextTop, nextParameter, ?_⟩
        rw [residual, remaining, remainder_stopped hPA gain_defined (Or.inl rfl)]
        simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA] using first
      · have rest := extension_tail hPA sized
        have restNe := extension_nonzero hPA (bottom_nonzero hPA bottomNe) rest
        obtain ⟨lastTop, lastParameter, run⟩ := ih (unread word) (unread_lt hPA wordNe)
          length nextTop nextParameter (fstC A stack) (sndC A stack) rest
        refine ⟨lastTop, lastParameter, ?_⟩
        rw [residual]
        exact first.trans hPA ((resume hPA _ _ _ _ _ restNe).trans hPA run)
    · let rank := subA A (subA A (fstC A word) (ofNatA A 1)) (ofNatA A 1)
      let output := ModelRows.output hPA (addA A parameter (fstC A (sndC A word))) rank
        (succA A cache) (ModelCalculus.header cache) (pairC A top stack)
      have nonzero := extension_nonzero hPA (bottom_nonzero hPA bottomNe) sized
      have first := command_emits hPA top parameter cache stack word pop nonzero
      have size : Extension (addA A length (gain rank)) (sndC A output)
          (pairC A bottom (zeroA A)) := emitted_length hPA _ rank cache top stack length bottom sized
      obtain ⟨lastTop, lastParameter, run⟩ := ih (unread word) (unread_lt hPA wordNe)
        (addA A length (gain rank)) (zeroA A) (zeroA A) (fstC A output) (sndC A output) size
      refine ⟨lastTop, lastParameter, ?_⟩
      have residual : remaining hPA (succA A length) word =
          remaining hPA (succA A (addA A length (gain rank))) (unread word) := by
        rw [remaining, remainder_running hPA gain_defined
          ((basicLaws_of_model hPA).succ_ne_zero _) wordNe,
          heightAfter, ite_eq_right pop, pa_succ_add hPA]
      rw [residual]
      exact first.trans hPA run
  exact all word

noncomputable def epoch (bottom parameter word : A) : A :=
  ready (zeroA A) parameter (zeroA A) (pairC A bottom (zeroA A)) word

noncomputable abbrev residual (word : A) : A := remaining hPA (ofNatA A 1) word

theorem residual_defined : DefinableFun1 A (residual hPA) :=
  (remainder_defined hPA gain_defined).app₂ (.const (ofNatA A 1)) (.proj 0)

theorem residual_bounded (word : A) : leA A (residual hPA word) (sndC A (sndC A word)) :=
  remainder_le_unread hPA gain_defined ((basicLaws_of_model hPA).succ_ne_zero _) word

theorem residual_exhausted (word : A)
    (large : leA A (addA A (sndC A (sndC A word)) (ofNatA A 2)) (fstC A word)) :
    residual hPA word = zeroA A :=
  remainder_zero_of_tag hPA gain_defined (gain_growth hPA) word large

theorem epoch_step (bottom parameter word : A) (bottomNe : bottom ≠ zeroA A) :
    ∃ nextParameter, Continues hPA (epoch bottom parameter word)
      (epoch (succA A bottom) nextParameter (addA A bottom (residual hPA word))) := by
  obtain ⟨lastTop, nextParameter, run⟩ := complete hPA bottom bottomNe word
    (zeroA A) (zeroA A) parameter (zeroA A) (pairC A bottom (zeroA A))
    (extension_refl hPA _)
  refine ⟨nextParameter, run.trans hPA ?_⟩
  have refill := advance hPA
    (waiting lastTop nextParameter bottom (zeroA A) (residual hPA word))
  simpa only [waiting, epoch, ready, ModelSource.next, ModelSource.phase,
    ModelSource.top, ModelSource.parameter, ModelSource.cache, ModelSource.stack,
    ModelSource.word, ModelSource.code, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    ite_true, ModelSource.resume, pa_add_comm hPA (residual hPA word) bottom,
    residual, pa_ofNat_succ, pa_ofNat_zero,
    pa_add_comm hPA (remaining hPA (succA A (zeroA A)) word) bottom] using refill

end NFCS149.ModelPlan
