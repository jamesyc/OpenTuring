/- The trace definitions and their codings follow Cryptids CProofArith (Apache 2.0). -/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Arithmetic
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification

@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- A fixed finite stack prefix preserves definability at every source arity. -/
theorem stack_defined (xs : List A) {n : Nat} {f : (Fin n → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) :
    FiniteDefinableFunction L_arith A (fun args => xs.foldr (pairC A) (f args)) := by
  induction xs with
  | nil => exact hf
  | cons p ps ih => exact (pa_definableFun2_pairC hPA).app₂ (.const p) ih

/-- Encoding a memory after prefix insertion preserves arbitrary finite arity. -/
theorem prepend_defined (E : AxiomPrefix A) {n : Nat} {f : (Fin n → A) → A}
    (hf : FiniteDefinableFunction L_arith A f) :
    FiniteDefinableFunction L_arith A
      (fun args => encodeMemory A ((prepare (arithmeticOperations A)) E (decodeMemory A (f args)))) := by
  rcases E with ⟨entries⟩
  cases entries with
  | nil => simpa only [prepare, AxiomPrefix.prepend, pa_encodeMemory_decode hPA] using hf
  | cons p ps =>
    simp only [encodeMemory, prepare, AxiomPrefix.prepend, decodeMemory, pa_cPair_cUnpair hPA]
    exact (pa_definableFun2_cPair hPA).app₂ (.const p)
      ((pa_definableFun2_cPair hPA).app₂
        (stack_defined hPA ps ((pa_definableFun2_pairC hPA).app₂
          ((pa_definableFun1_cFst hPA).comp hf)
          ((pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp hf))))
        ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp hf)))

open Classical in
private theorem tailStep_dispatch (E : AxiomPrefix A) (z z' : A) :
    let code := subA A (cFstA A z) (ofNatA A 1)
    let inherited := fstC A code = zeroA A ∨ fstC A code = ofNatA A 1
    let prepared := cPairA A (cFstA A z) (encodeMemory A ((prepare (arithmeticOperations A)) E (decodeMemory A (cSndA A z))))
    TailStepCode E z z' ↔
      (inherited ∧ (OpenTuring.Calculus.CGB2.BeforeAX.Internal.TailStepCode (A := A) ⟨[]⟩) z z') ∨ (¬inherited ∧ (OpenTuring.Calculus.CGB2.BeforeAX.Internal.TailStepCode (A := A) ⟨[]⟩) prepared z') := by
  intro code inherited prepared
  have conversion (w : A) (head : cFstA A z = succA A w) : code = w := by
    change subA A (cFstA A z) (ofNatA A 1) = w
    rw [head]
    apply pa_sub_eq_of_add_eq hPA
    rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_succ_add hPA, pa_zero_add hPA]
  have prepared_fst : cFstA A prepared = cFstA A z :=
    (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).1
  have prepared_mem : decodeMemory A (cSndA A prepared) = (prepare (arithmeticOperations A)) E (decodeMemory A (cSndA A z)) := by
    have snd : cSndA A prepared = encodeMemory A ((prepare (arithmeticOperations A)) E (decodeMemory A (cSndA A z))) :=
      (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
    rw [snd, pa_decodeMemory_encode hPA]
  by_cases guard : inherited
  · simp only [guard, true_and, not_true_eq_false, false_and, or_false]
    unfold TailStepCode
    apply exists_congr
    intro w
    apply and_congr_right
    intro head
    rw [stepWord_dispatch, ← conversion w head]
    exact iff_of_eq (congrArg (· = _) (ite_eq_left guard))
  · simp only [guard, false_and, not_false_eq_true, true_and, false_or]
    unfold TailStepCode
    simp only [prepared_fst, prepared_mem]
    apply exists_congr
    intro w
    apply and_congr_right
    intro head
    rw [stepWord_dispatch, ← conversion w head]
    exact iff_of_eq (congrArg (· = _) (ite_eq_right guard))

theorem tailStep_defined (E : AxiomPrefix A) :
    FiniteDefinable L_arith A (fun args : Fin 2 → A => TailStepCode E (args 0) (args 1)) := by
  have first := FiniteDefinableFunction.proj (L := L_arith) (A := A) (0 : Fin 2)
  have last := FiniteDefinableFunction.proj (L := L_arith) (A := A) (1 : Fin 2)
  have code := (pa_definableFun2_sub hPA).app₂
    ((pa_definableFun1_cFst hPA).comp first) (.const (ofNatA A 1))
  have tag := (pa_definableFun1_fstC hPA).comp code
  have guard := (tag.eq (.const (zeroA A))).or (tag.eq (.const (ofNatA A 1)))
  have prepare := (pa_definableFun2_cPair hPA).app₂
    ((pa_definableFun1_cFst hPA).comp first)
    (prepend_defined hPA E ((pa_definableFun1_cSnd hPA).comp first))
  have old := pa_tailStep_empty_definable hPA
  exact FiniteDefinable.equiv (fun args => tailStep_dispatch hPA E (args 0) (args 1))
    ((guard.and (old.app₂ first last)).or (guard.not.and (old.app₂ prepare last)))

/-- Definability of a tail trace, with any finite tuple of external arguments. -/
theorem tailReaches_defined (E : AxiomPrefix A) {n : Nat}
    {fk fa fb ft0 fm0 ftk fmk : (Fin n → A) → A}
    (hk : FiniteDefinableFunction L_arith A fk)
    (ha : FiniteDefinableFunction L_arith A fa) (hb : FiniteDefinableFunction L_arith A fb)
    (ht0 : FiniteDefinableFunction L_arith A ft0) (hm0 : FiniteDefinableFunction L_arith A fm0)
    (htk : FiniteDefinableFunction L_arith A ftk) (hmk : FiniteDefinableFunction L_arith A fmk) :
    FiniteDefinable L_arith A (fun args =>
      TailReaches E (fk args) (fa args) (fb args) (ft0 args) (fm0 args) (ftk args) (fmk args)) := by
  have first := pa_definable_beta hPA ha hb (.const (zeroA A))
  have last := pa_definable_beta hPA ha hb hk
  have atIndex := pa_definable_beta hPA (ha.reindex Fin.castSucc) (hb.reindex Fin.castSucc)
    (.proj (Fin.last n))
  have atSuccessor := pa_definable_beta hPA (ha.reindex Fin.castSucc) (hb.reindex Fin.castSucc)
    (definable_succ.comp (.proj (Fin.last n)))
  have steps := (tailStep_defined hPA E).app₂ atIndex atSuccessor
  have allSteps : FiniteDefinable L_arith A (fun args => ∀ i, ltA A i (fk args) →
      TailStepCode E (betaA A (fa args) (fb args) i) (betaA A (fa args) (fb args) (succA A i))) := by
    apply FiniteDefinable.all
    simpa only [Fin.init_def, Function.comp_def] using
      (definable_lt.app₂ (.proj (Fin.last n)) (hk.reindex Fin.castSucc)).imp steps
  refine FiniteDefinable.equiv (fun args => ?_)
    ((first.eq ((pa_definableFun2_cPair hPA).app₂ ht0 hm0)).and
      (allSteps.and (last.eq ((pa_definableFun2_cPair hPA).app₂ htk hmk))))
  rfl

/-- Successful tail execution is definable without packing external arguments
into an extra arithmetic code. -/
theorem tailExecSome_defined (E : AxiomPrefix A) {n : Nat}
    {ftail fm0 fm1 : (Fin n → A) → A}
    (ht : FiniteDefinableFunction L_arith A ftail)
    (hm0 : FiniteDefinableFunction L_arith A fm0) (hm1 : FiniteDefinableFunction L_arith A fm1) :
    FiniteDefinable L_arith A (fun args =>
      TailExecSome E (ftail args) (decodeMemory A (fm0 args)) (decodeMemory A (fm1 args))) := by
  have body := tailReaches_defined hPA E
    (.proj ((0 : Fin 3).natAdd n)) (.proj ((1 : Fin 3).natAdd n))
    (.proj ((2 : Fin 3).natAdd n))
    (ht.reindex (Fin.castAdd 3)) (hm0.reindex (Fin.castAdd 3)) (.const (zeroA A))
    (hm1.reindex (Fin.castAdd 3))
  refine FiniteDefinable.equiv (fun args => ?_) (body.exists_tuple 3)
  simp only [TailExecSome, pa_encodeMemory_decode hPA, Function.comp_def,
    Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨k, a, b, trace⟩
    exact ⟨![k, a, b], trace⟩
  · rintro ⟨witness, trace⟩
    exact ⟨witness 0, witness 1, witness 2, trace⟩

/-- Halting tail execution is definable with an explicit tuple of trace witnesses. -/
theorem tailExecNone_defined (E : AxiomPrefix A) {n : Nat}
    {ftail fm0 : (Fin n → A) → A}
    (ht : FiniteDefinableFunction L_arith A ftail) (hm0 : FiniteDefinableFunction L_arith A fm0) :
    FiniteDefinable L_arith A (fun args => TailExecNone E (ftail args) (decodeMemory A (fm0 args))) := by
  have k := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((0 : Fin 5).natAdd n)
  have a := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((1 : Fin 5).natAdd n)
  have b := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((2 : Fin 5).natAdd n)
  have word := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((3 : Fin 5).natAdd n)
  have memory := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((4 : Fin 5).natAdd n)
  have top := (pa_definableFun1_cFst hPA).comp memory
  have hypothesis := (pa_definableFun1_cSnd hPA).comp
    ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp memory))
  have stopped := (((pa_definableFun1_fstC hPA).comp word).eq (.const (zeroA A))).and
    ((definable_add.app₂ top hypothesis).eq (.const (ofNatA A 1)))
  have trace := tailReaches_defined hPA E k a b (ht.reindex (Fin.castAdd 5))
    (hm0.reindex (Fin.castAdd 5)) (definable_succ.comp word) memory
  refine FiniteDefinable.equiv (fun args => ?_) ((trace.and stopped).exists_tuple 5)
  simp only [TailExecNone, pa_encodeMemory_decode hPA]
  simp only [stepWord_none_iff, decodeMemory, Function.comp_def, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨k, a, b, word, memory, trace, stopped⟩
    exact ⟨![k, a, b, word, memory], trace, stopped⟩
  · rintro ⟨witness, trace, stopped⟩
    exact ⟨witness 0, witness 1, witness 2, witness 3, witness 4, trace, stopped⟩

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
