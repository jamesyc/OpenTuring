/- Scheduler arithmetic adapted from Cryptids CProofArith (Apache 2.0).
Copyright (c) 2026 Google LLC. -/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Definability
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Traces
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

omit hPA in
open Classical in
theorem enum_some_iff (s t : EnumeratorState A) :
    ((stepEnumerator (arithmeticOperations A)) E s = some t) ↔
      t.np = (if s.pl = zeroA A then succA A s.np else s.np) ∧
      (stepWord (arithmeticOperations A)) E (if s.pl = zeroA A then pairC A (zeroA A) s.np else subA A s.pl (ofNatA A 1)) s.mem =
        some (t.pl,t.mem) := by
  classical
  unfold stepEnumerator
  cases h : (stepWord (arithmeticOperations A)) E (if s.pl = zeroA A then pairC A (zeroA A) s.np else
      subA A s.pl (ofNatA A 1)) s.mem with
  | none => simp [h]
  | some out =>
    cases out
    cases t
    simp [h, eq_comm]

theorem stepWord_defined {n : Nat} {fc fm ft fo : (Fin n → A) → A}
    (hc : FiniteDefinableFunction L_arith A fc) (hm : FiniteDefinableFunction L_arith A fm)
    (ht : FiniteDefinableFunction L_arith A ft) (ho : FiniteDefinableFunction L_arith A fo) :
    FiniteDefinable L_arith A (fun args => (stepWord (arithmeticOperations A)) E (fc args) (decodeMemory A (fm args)) =
      some (ft args, decodeMemory A (fo args))) := by
  have defined := (tailStep_defined hPA E).app₂
    ((pa_definableFun2_cPair hPA).app₂ (definable_succ.comp hc) hm)
    ((pa_definableFun2_cPair hPA).app₂ ht ho)
  refine FiniteDefinable.equiv (fun args => ?_) defined
  simp only [TailStepCode, cFstA, cSndA, pa_cUnpair_cPair hPA]
  constructor
  · intro h
    exact ⟨fc args, rfl, h⟩
  · rintro ⟨word, eq, h⟩
    rwa [←(basicLaws_of_model hPA).succ_inj eq] at h

theorem stepCode_defined :
    FiniteDefinable L_arith A (fun args : Fin 2 → A => StepCode E (args 0) (args 1)) := by
  classical
  have sx := FiniteDefinableFunction.proj (L := L_arith) (A := A) (0 : Fin 2)
  have sy := FiniteDefinableFunction.proj (L := L_arith) (A := A) (1 : Fin 2)
  have np := (pa_definableFun1_cFst hPA).comp sx
  have pl := (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp sx)
  have mem := (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp sx)
  have nextNp := (pa_definableFun1_cFst hPA).comp sy
  have nextPl := (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp sy)
  have nextMem := (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp sy)
  have empty := pl.eq (.const (zeroA A))
  have opened := (nextNp.eq (definable_succ.comp np)).and
    (stepWord_defined hPA (E := E)
      ((pa_definableFun2_pairC hPA).app₂ (.const (zeroA A)) np) mem nextPl nextMem)
  have continued := (nextNp.eq np).and
    (stepWord_defined hPA (E := E)
      ((pa_definableFun2_sub hPA).app₂ pl (.const (ofNatA A 1))) mem nextPl nextMem)
  refine FiniteDefinable.equiv (fun args => ?_) ((empty.and opened).or (empty.not.and continued))
  rw [StepCode, enum_some_iff]
  simp only [decodeEnumeratorState]
  by_cases h : cFstA A (cSndA A (args 0)) = zeroA A <;> simp [h]

theorem enumNone_defined {n : Nat} {f : (Fin n → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) :
    FiniteDefinable L_arith A (fun args => (stepEnumerator (arithmeticOperations A)) E (decodeEnumeratorState A (f args)) = none) := by
  classical
  refine FiniteDefinable.equiv (fun args => ?_) (pa_definable_stepEnumerator_none hPA hf)
  let s := decodeEnumeratorState A (f args)
  change ((stepEnumerator (arithmeticOperations A)) E s = none) ↔ ((stepEnumerator (arithmeticOperations A) ⟨[]⟩) s = none)
  simp only [stepEnumerator, Option.map_eq_none_iff, stepWord_none_iff]

theorem reaches_defined {n : Nat} {fk fa fb fs ft : (Fin n → A) → A}
    (hk : FiniteDefinableFunction L_arith A fk) (ha : FiniteDefinableFunction L_arith A fa)
    (hb : FiniteDefinableFunction L_arith A fb) (hs : FiniteDefinableFunction L_arith A fs)
    (ht : FiniteDefinableFunction L_arith A ft) :
    FiniteDefinable L_arith A (fun args => Reaches E (fk args) (fa args) (fb args)
      (decodeEnumeratorState A (fs args)) (decodeEnumeratorState A (ft args))) := by
  have first := pa_definable_beta hPA ha hb (.const (zeroA A))
  have last := pa_definable_beta hPA ha hb hk
  have steps := (stepCode_defined hPA (E := E)).app₂
    (pa_definable_beta hPA (ha.reindex Fin.castSucc) (hb.reindex Fin.castSucc) (.proj (Fin.last n)))
    (pa_definable_beta hPA (ha.reindex Fin.castSucc) (hb.reindex Fin.castSucc)
      (definable_succ.comp (.proj (Fin.last n))))
  have allSteps : FiniteDefinable L_arith A (fun args => ∀ i, ltA A i (fk args) →
      StepCode E (betaA A (fa args) (fb args) i) (betaA A (fa args) (fb args) (succA A i))) := by
    apply FiniteDefinable.all
    simpa only [Fin.init_def, Function.comp_def] using
      (definable_lt.app₂ (.proj (Fin.last n)) (hk.reindex Fin.castSucc)).imp steps
  refine FiniteDefinable.equiv (fun args => ?_) ((first.eq hs).and (allSteps.and (last.eq ht)))
  simp only [Reaches, OpenTuring.Arithmetic.BetaTraces.Trace, pa_encodeEnumeratorState_decode hPA]

theorem enum_single {s t : EnumeratorState A} (step : (stepEnumerator (arithmeticOperations A)) E s = some t) :
    ∃ a b, Reaches E (ofNatA A 1) a b s t := by
  apply OpenTuring.Arithmetic.BetaTraces.single hPA
  simpa only [StepCode,pa_decodeEnumeratorState_encode hPA] using step

theorem halt_of_reach {k a b : A} {s : EnumeratorState A}
    (first : Reaches E k a b ((initialState (arithmeticOperations A))) s)
    (rest : ∃ n c d t, Reaches E n c d s t ∧ (stepEnumerator (arithmeticOperations A)) E t = none) : Halts E := by
  obtain ⟨n,c,d,t,second,stop⟩ := rest
  obtain ⟨e,f,together⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA first second
  exact ⟨addA A k n,e,f,t,together,stop⟩

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
