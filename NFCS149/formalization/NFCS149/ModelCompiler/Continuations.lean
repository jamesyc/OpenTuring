module

public import NFCS149.ModelSourceDefinability
public import NFCS149.ModelRowsStack

/-! Uniform command-word continuations inside arbitrary PA models.
Each continuation preserves actual internal source halting. A command that
has already reached its alarm is therefore harmless to this compilation API.
-/

@[expose] public section
namespace NFCS149.ModelCompiler

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.RegisterMachine.ModelMacros
open OpenTuring.Calculus.BinaryImplication.Model

variable {A : Type} [L_arith.Structure A]

noncomputable def ready (top parameter cache stack word : A) : A :=
  ModelSource.code (ofNatA A 1) top parameter cache stack word

noncomputable def waiting (top parameter cache stack word : A) : A :=
  ModelSource.code (zeroA A) top parameter cache stack word

noncomputable def popWord (immediate tail : A) : A :=
  pairC A (zeroA A) (pairC A immediate tail)

noncomputable def compareWord (immediate tail : A) : A :=
  pairC A (ofNatA A 1) (pairC A immediate tail)

noncomputable def emitWord (rank immediate tail : A) : A :=
  pairC A (succA A (succA A rank)) (pairC A immediate tail)

variable (hPA : A ⊨ PA)

noncomputable abbrev Halts (state : A) : Prop :=
  IterationHalts (ModelSource.next hPA) ModelSource.alarm state

def Continues (first last : A) : Prop := Halts hPA last → Halts hPA first

include hPA

theorem halts_defined : Definable1 A (Halts hPA) :=
  iterationHalts_defined hPA (ModelSource.next_defined hPA) (ModelSource.alarm_defined hPA)

theorem continues_defined {n : Nat} {first last : (Fin n → A) → A}
    (df : FiniteDefinableFunction L_arith A first)
    (dl : FiniteDefinableFunction L_arith A last) :
    FiniteDefinable L_arith A (fun xs => Continues hPA (first xs) (last xs)) :=
  ((halts_defined hPA).comp dl).imp ((halts_defined hPA).comp df)

theorem ready_defined {n : Nat} {top parameter cache stack word : (Fin n → A) → A}
    (dt : FiniteDefinableFunction L_arith A top)
    (dp : FiniteDefinableFunction L_arith A parameter)
    (dc : FiniteDefinableFunction L_arith A cache)
    (ds : FiniteDefinableFunction L_arith A stack)
    (dw : FiniteDefinableFunction L_arith A word) :
    FiniteDefinableFunction L_arith A (fun xs =>
      ready (top xs) (parameter xs) (cache xs) (stack xs) (word xs)) :=
  ModelSource.code_defined hPA (.const (ofNatA A 1)) dt dp dc ds dw

theorem Continues.refl (state : A) : Continues hPA state state := fun proof => proof

theorem Continues.trans {first middle last : A}
    (before : Continues hPA first middle) (after : Continues hPA middle last) :
    Continues hPA first last := fun proof => before (after proof)

theorem advance (state : A) : Continues hPA state (ModelSource.next hPA state) := by
  rintro ⟨length, last, trace, stopped⟩
  have edge : Iterates (ModelSource.next hPA) (ofNatA A 1) state (ModelSource.next hPA state) :=
    OpenTuring.Arithmetic.BetaTraces.single hPA rfl
  exact ⟨addA A (ofNatA A 1) length, last, Iteration.trans hPA edge trace, stopped⟩

theorem command (top parameter cache stack word : A) :
    Continues hPA (ready top parameter cache stack word)
      (ModelSource.command hPA top parameter cache stack word) := by
  have result := advance hPA (ready top parameter cache stack word)
  simpa only [ready, ModelSource.next, ModelSource.phase, ModelSource.top,
    ModelSource.parameter, ModelSource.cache, ModelSource.stack, ModelSource.word,
    ModelSource.code, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    show ofNatA A 1 ≠ zeroA A from (basicLaws_of_model hPA).succ_ne_zero _, ite_false] using result

theorem resume (top parameter cache stack word : A) (nonzero : stack ≠ zeroA A) :
    Continues hPA (waiting top parameter cache stack word) (ready top parameter cache stack word) := by
  have result := advance hPA (waiting top parameter cache stack word)
  simpa only [waiting, ready, ModelSource.next, ModelSource.phase, ModelSource.top,
    ModelSource.parameter, ModelSource.cache, ModelSource.stack, ModelSource.word,
    ModelSource.code, pa_fstC_pairC hPA, pa_sndC_pairC hPA, ite_true,
    ModelSource.resume, nonzero, ite_false] using result

theorem pop (top parameter cache stack immediate tail : A)
    (nonzero : sndC A stack ≠ zeroA A) :
    Continues hPA (ready top parameter cache stack (popWord immediate tail))
      (ready top (addA A parameter immediate) (fstC A stack) (sndC A stack) tail) := by
  have first := command hPA top parameter cache stack (popWord immediate tail)
  simp only [ModelSource.command, popWord, pa_fstC_pairC hPA, pa_sndC_pairC hPA, ite_true] at first
  exact first.trans hPA (resume hPA _ _ _ _ _ nonzero)

open Classical in
theorem compare (top parameter cache stack immediate tail : A)
    (nonzero : sndC A stack ≠ zeroA A) :
    Continues hPA (ready top parameter cache stack (compareWord immediate tail))
      (ready (if cache = imp top (addA A parameter immediate)
        then addA A parameter immediate else zeroA A)
        (zeroA A) (fstC A stack) (sndC A stack) tail) := by
  have first := command hPA top parameter cache stack (compareWord immediate tail)
  simp only [ModelSource.command, compareWord, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    show ofNatA A 1 ≠ zeroA A from (basicLaws_of_model hPA).succ_ne_zero _, ite_false, ite_true] at first
  exact first.trans hPA (resume hPA _ _ _ _ _ nonzero)

theorem emit (top parameter cache stack rank immediate tail : A)
    (nonzero : stack ≠ zeroA A) :
    let output := ModelRows.output hPA (addA A parameter immediate) rank (succA A cache)
      (ModelCalculus.header cache) (pairC A top stack)
    Continues hPA (ready top parameter cache stack (emitWord rank immediate tail))
      (ready (zeroA A) (zeroA A) (fstC A output) (sndC A output) tail) := by
  have first := command hPA top parameter cache stack (emitWord rank immediate tail)
  have tagZero : succA A (succA A rank) ≠ zeroA A :=
    (basicLaws_of_model hPA).succ_ne_zero _
  have tagOne : succA A (succA A rank) ≠ ofNatA A 1 :=
    fun equal => (basicLaws_of_model hPA).succ_ne_zero rank
      ((basicLaws_of_model hPA).succ_inj equal)
  simp only [ModelSource.command, emitWord, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    tagZero, tagOne, ite_false, pa_sub_succ_one hPA] at first
  exact first.trans hPA (resume hPA _ _ _ _ _
    (ModelRows.output_tail_nonzero hPA _ _ _ _ _ (ModelRows.pair_nonzero hPA top nonzero)))

theorem alarm (top parameter stack tail : A) :
    Halts hPA (ready top parameter (ofNatA A 2) stack (popWord (zeroA A) tail)) := by
  refine ⟨zeroA A, _, Iteration.zero hPA _, ?_⟩
  simp only [ModelSource.alarm, ready, popWord, ModelSource.phase, ModelSource.cache,
    ModelSource.word, ModelSource.code, pa_fstC_pairC hPA, pa_sndC_pairC hPA, and_self]
  exact ⟨(basicLaws_of_model hPA).succ_ne_zero _, trivial⟩

end NFCS149.ModelCompiler
