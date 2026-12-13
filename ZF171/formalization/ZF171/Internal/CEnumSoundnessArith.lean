/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.Internal.CEnumSimArith
public import ZF171.Internal.ArithVMSoundness
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Soundness

/-! At the enumerator entry every stored formula has a derivation. A halting
register trace forces a derivation of the contradiction code. Definability of
the proof predicate supplies the induction over the remaining trace length. -/

@[expose] public section

namespace ZF171.Internal
open OpenTuring.Arithmetic.Model.BinaryHistory ZF171.Verification
open OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.Calculus.CGB2 OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelReachability OpenTuring.FirstOrder

open ZF171.VM.TreeData

open _root_.FirstOrder _root_.FirstOrder.Language

section RMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

open OpenTuring.RegisterMachine.ModelTransfer

omit [L_arith.Structure A] hPA in
private theorem recordTree_pcCand_ne_halt :
    (nativeLogicalRegisterProgram) ⟨21, by decide⟩ ≠ .halt := by
  decide

omit [L_arith.Structure A] hPA in
private theorem recordTree_size_gtCand : 21 < registerDAG.size := by
  rw [registerDAG_size]; decide

/-- Program counter `21` (the `(BeforeAX.enumStep ⟨[]⟩)` loop head) of `nativeLogicalRegisterProgram`. -/
private abbrev pcCand : Fin registerDAG.size := ⟨21, recordTree_size_gtCand⟩

omit hPA in
/-- Code of the register machine state at the loop head holding store `st`. -/
private noncomputable def encAtCand (st : EnumeratorState A) : A :=
  encodeRMStateA A (⟨pcCand, storeToRegsA A st⟩ : ArithRMState A registerCount registerDAG.size)

omit hPA in
private theorem storeToRegsA_ne_of_ne {st st' : EnumeratorState A}
    (h : st'.np ≠ st.np ∨ st'.pl ≠ st.pl) :
    (⟨pcCand, storeToRegsA A st⟩ : ArithRMState A registerCount registerDAG.size) ≠
      ⟨pcCand, storeToRegsA A st'⟩ := by
  intro heq
  have hregs := congrArg ArithRMState.regs heq
  rcases h with hnp | hpl
  · exact hnp (congrFun hregs ⟨0, by decide⟩).symm
  · exact hpl (congrFun hregs ⟨8, by decide⟩).symm

omit hPA in
private theorem encAtCand_eq (st : EnumeratorState A) :
    encAtCand st =
      cPairA A (ofNatA A 21) (cPairA A st.np (cPairA A st.mem.t (cPairA A st.mem.w
        (cPairA A (zeroA A) (cPairA A st.mem.d (cPairA A st.mem.h
          (cPairA A (zeroA A) (cPairA A (zeroA A) (cPairA A st.pl (zeroA A)))))))))) := rfl

private theorem definableFun1_encAtCand_dec :
    DefinableFun1 A (fun w => encAtCand (decodeEnumeratorState A (cSndA A w))) := by
  have fstc : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have fnp : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).np) :=
    (pa_definableFun1_cFst hPA).comp fstc
  have fpl : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).pl) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have fm : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have ft : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.t) :=
    (pa_definableFun1_cFst hPA).comp fm
  have fw : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.w) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fm)
  have fd : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.d) :=
    (pa_definableFun1_cFst hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  have fh : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.h) :=
    (pa_definableFun1_cSnd hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  have heq : (fun w => encAtCand (decodeEnumeratorState A (cSndA A w))) =
      (fun w => cPairA A (ofNatA A 21)
        (cPairA A (decodeEnumeratorState A (cSndA A w)).np
          (cPairA A (decodeEnumeratorState A (cSndA A w)).mem.t
            (cPairA A (decodeEnumeratorState A (cSndA A w)).mem.w
              (cPairA A (zeroA A)
                (cPairA A (decodeEnumeratorState A (cSndA A w)).mem.d
                  (cPairA A (decodeEnumeratorState A (cSndA A w)).mem.h
                    (cPairA A (zeroA A) (cPairA A (zeroA A)
                      (cPairA A (decodeEnumeratorState A (cSndA A w)).pl (zeroA A))))))))))) := by
    funext w; exact encAtCand_eq _
  rw [heq]
  exact DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _)
    (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fnp (DefinableFun1.app2 (pa_definableFun2_cPair hPA) ft
      (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fw (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fd
          (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fh (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
            (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA)
              (DefinableFun1.const (zeroA A)) (DefinableFun1.app2 (pa_definableFun2_cPair hPA) fpl
                (DefinableFun1.const (zeroA A)))))))))))

private theorem definable2_cStoreProofInv_dec (defined : Definable1 A (CProofA A)) :
    Definable2 A (fun (_ w : A) => CStoreProofInv A hPA (decodeEnumeratorState A (cSndA A w))) := by
  have fstc : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
  have fm : DefinableFun1 A (fun w => cSndA A (cSndA A (cSndA A w))) :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fstc)
  have ft : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.t) :=
    (pa_definableFun1_cFst hPA).comp fm
  have fw : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.w) :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp fm)
  have fh : DefinableFun1 A (fun w => (decodeEnumeratorState A (cSndA A w)).mem.h) :=
    (pa_definableFun1_cSnd hPA).comp
      ((pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp fm))
  refine Definable2.of_right ?_
  unfold CStoreProofInv
  exact (Definable1.comp_fun (pa_definable1_cProofSwA hPA defined) ft).and
    ((Definable1.comp_fun (pa_definable1_cProofSwA hPA defined) fh).and
      (Definable1.comp_fun (pa_definable1_cStackAllProofA hPA defined) fw))

private theorem definable1_enumInv (defined : Definable1 A (CProofA A)) (k a b : A) :
    Definable1 A (fun d : A => ∀ w : A,
      addA A (cFstA A w) d = k →
      betaA A a b (cFstA A w) = encAtCand (decodeEnumeratorState A (cSndA A w)) →
      CStoreProofInv A hPA (decodeEnumeratorState A (cSndA A w)) →
      CInconsistentA A) := by
  refine Definable1.all ?_
  have fi : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
  have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
    Definable2.eq_fun2
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
      (DefinableFun2.const k)
  have h2 : Definable2 A (fun (_ w : A) => betaA A a b (cFstA A w) =
      encAtCand (decodeEnumeratorState A (cSndA A w))) :=
    Definable2.of_right (Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp fi)
      (definableFun1_encAtCand_dec hPA))
  exact h1.imp (h2.imp ((definable2_cStoreProofInv_dec hPA defined).imp
    (Definable2.const (CInconsistentA A))))

/-- Loop invariant for the backward enumerator soundness induction. -/
private def EnumInv (k a b d : A) : Prop :=
  ∀ w : A,
    addA A (cFstA A w) d = k →
    betaA A a b (cFstA A w) = encAtCand (decodeEnumeratorState A (cSndA A w)) →
    CStoreProofInv A hPA (decodeEnumeratorState A (cSndA A w)) →
    CInconsistentA A

private theorem enumInv_step {k a b : A} {s_halt : ArithRMState A registerCount registerDAG.size}
    (hhalt_tr : ArithRMReaches A (nativeLogicalRegisterProgram) k a b
      ⟨pcCand, storeToRegsA A (initialState (arithmeticOperations A))⟩ s_halt)
    (hhalt_pc : (nativeLogicalRegisterProgram) s_halt.pc = .halt)
    (d : A) (ih : ∀ y : A, ltA A y d → EnumInv hPA k a b y) : EnumInv hPA k a b d := by
  intro w hid hcur hinv
  have hstep_inv := cStoreProofInv_step hPA hinv
  have hsim := cEnumStep_sim_recordProgA hPA (decodeEnumeratorState A (cSndA A w))
  cases hce : stepEnumerator (arithmeticOperations A) ⟨[]⟩ (decodeEnumeratorState A (cSndA A w)) with
  | none =>
    rw [hce] at hstep_inv
    exact hstep_inv
  | some st' =>
    rw [hce] at hstep_inv hsim
    rcases hsim with ⟨len, am, bm, hreach⟩
    have hne : (⟨pcCand, storeToRegsA A (decodeEnumeratorState A (cSndA A w))⟩ :
          ArithRMState A registerCount registerDAG.size) ≠ ⟨pcCand, storeToRegsA A st'⟩ :=
      storeToRegsA_ne_of_ne (cEnumStepA_ne_of_some hPA hce)
    have hcur' : betaA A a b (cFstA A w) =
        encodeRMStateA A (⟨pcCand, storeToRegsA A (decodeEnumeratorState A (cSndA A w))⟩ :
          ArithRMState A registerCount registerDAG.size) := hcur
    rcases arithRMReaches_advance_nonhalted hPA hhalt_tr hhalt_pc hid hcur' hreach
        recordTree_pcCand_ne_halt hne with ⟨d', hid', hbm, hd'_lt⟩
    have hw'1 : cFstA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st')) =
        addA A (cFstA A w) len := by
      simp only [cFstA, pa_cUnpair_cPair hPA]
    have hw'2 : decodeEnumeratorState A
        (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st'))) = st' := by
      simp only [cSndA, pa_cUnpair_cPair hPA, pa_decodeEnumeratorState_encode hPA]
    have h1 : addA A (cFstA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st'))) d' = k :=
      by
      rw [hw'1]; exact hid'
    have h2 : betaA A a b (cFstA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st'))) =
        encAtCand (decodeEnumeratorState A
          (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st')))) := by
      rw [hw'1, hw'2]; exact hbm
    have h3 : CStoreProofInv A hPA (decodeEnumeratorState A
        (cSndA A (cPairA A (addA A (cFstA A w) len) (encodeEnumeratorState A st')))) := by
      rw [hw'2]; exact hstep_inv
    exact ih d' hd'_lt _ h1 h2 h3

/-- **Backward Enumerator Soundness Inside Any `A ⊨ PA`**:
if `nativeLogicalRegisterProgram` halts from `arithRecordCanonicalState A`, then `CInconsistentA A`. -/
theorem cInconsistentA_of_rmHalts (defined : Definable1 A (CProofA A))
    (hrm : ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A)) :
    CInconsistentA A := by
  rw [arithRecordCanonicalState_eq_storeToRegsA] at hrm
  have hrm' : ArithRMHalts A (nativeLogicalRegisterProgram)
      (⟨pcCand, storeToRegsA A (initialState (arithmeticOperations A))⟩ : ArithRMState A registerCount registerDAG.size) :=
    hrm
  rcases hrm' with ⟨k, a, b, s_halt, hhalt_tr, hhalt_pc⟩
  have hdef : Definable1 A (EnumInv hPA k a b) := definable1_enumInv hPA defined k a b
  have hall : ∀ d : A, EnumInv hPA k a b d :=
    pa_strong_induction hPA (P := EnumInv hPA k a b) hdef (enumInv_step hPA hhalt_tr hhalt_pc)
  have hw0_1 : cFstA A (cPairA A (zeroA A) (encodeEnumeratorState A (initialState (arithmeticOperations A)))) = zeroA A := by
    simp only [cFstA, pa_cUnpair_cPair hPA]
  have hw0_2 : decodeEnumeratorState A
      (cSndA A (cPairA A (zeroA A) (encodeEnumeratorState A (initialState (arithmeticOperations A))))) = initialState (arithmeticOperations A) := by
    simp only [cSndA, pa_cUnpair_cPair hPA, pa_decodeEnumeratorState_encode hPA]
  have h1 : addA A (cFstA A (cPairA A (zeroA A) (encodeEnumeratorState A (initialState (arithmeticOperations A))))) k = k := by
    rw [hw0_1, pa_zero_add hPA]
  have h2 : betaA A a b (cFstA A (cPairA A (zeroA A) (encodeEnumeratorState A (initialState (arithmeticOperations A))))) =
      encAtCand (decodeEnumeratorState A (cSndA A (cPairA A (zeroA A) (encodeEnumeratorState A
        (initialState (arithmeticOperations A)))))) := by
    rw [hw0_1, hw0_2]; exact hhalt_tr.1
  have h3 : CStoreProofInv A hPA
      (decodeEnumeratorState A (cSndA A (cPairA A (zeroA A) (encodeEnumeratorState A (initialState (arithmeticOperations A)))))) := by
    rw [hw0_2]; exact cStoreProofInv_init hPA
  exact hall k _ h1 h2 h3

/-- The internal halting sentence detects a proof of contradiction in this model. -/
theorem sigma1Halts_iff_cInconsistentA (defined : Definable1 A (CProofA A)) :
    (A ⊨ sigma1Halts candidate) ↔ CInconsistentA A :=
  ⟨fun h => cInconsistentA_of_rmHalts hPA defined (zf171_rmHalts_of_sigma1Halts hPA h),
   sigma1Halts_of_cInconsistentA hPA⟩

end RMSoundness

end ZF171.Internal
