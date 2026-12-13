/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.EnumerationSoundness
public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication

@[expose] public section
namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model OpenTuring.FirstOrder
section CProofAClosure
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The proof language has no order guard on the fourth operand once the
restricted implication rules are closed under modus ponens. -/
theorem cProofA_axA7_any (a d h u : A) : CProofA A (cAxA7A A a d h u) := by
  let rules : OpenTuring.Calculus.SevenHead.RestrictedImplication.Rules
      (cIA A) (leA A) (fun p => PLift (CProofA A p)) := {
    mp := fun p q => ⟨cProofA_mp hPA p.down q.down⟩
    row := fun _ _ _ _ below => ⟨cProofA_axA7 hPA below⟩
    refl := pa_le_refl hPA
    boundLeft := fun b below => pa_le_trans hPA below (pa_left_le_cI hPA _ b)
    boundRight := fun a below => pa_le_trans hPA below (pa_right_le_cI hPA a _) }
  exact (OpenTuring.Calculus.SevenHead.RestrictedImplication.rho8All rules d h a u).down

theorem pa_swA_cISwA (a b : A) :
    swA A hPA (cISwA A a b) = cIA A (swA A hPA a) (swA A hPA b) := by
  have h := congrArg (swA A hPA) (pa_swA_cIA hPA (swA A hPA a) (swA A hPA b))
  simpa only [pa_swA_invol hPA] using h.symm

theorem pa_swA_cQSwA (x a : A) :
    swA A hPA (cQSwA A x a) = cQA A (swA A hPA x) (swA A hPA a) := by
  have h := congrArg (swA A hPA) (pa_swA_cQA hPA (swA A hPA x) (swA A hPA a))
  simpa only [pa_swA_invol hPA] using h.symm

theorem pa_swA_cAxA16SwA (a d h : A) :
    swA A hPA (cAxA16SwA A a d h) = cAxA16A A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA16A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA2SwA (d h : A) :
    swA A hPA (cAxA2SwA A d h) = cAxA2A A (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA2A hPA (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA5'SwA (a d h : A) :
    swA A hPA (cAxA5'SwA A a d h) = cAxA5'A A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxA5'A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxA7SwA (a d h u : A) :
    swA A hPA (cAxA7SwA A a d h u) =
      cAxA7A A (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u) := by
  have h0 :=
    congrArg (swA A hPA) (pa_swA_cAxA7A hPA (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u))
  simpa only [pa_swA_invol hPA] using h0.symm

theorem pa_swA_cAxGSwA (a d h : A) :
    swA A hPA (cAxGSwA A a d h) = cAxGA A (swA A hPA a) (swA A hPA d) (swA A hPA h) := by
  have h0 := congrArg (swA A hPA) (pa_swA_cAxGA hPA (swA A hPA a) (swA A hPA d) (swA A hPA h))
  simpa only [pa_swA_invol hPA] using h0.symm

end CProofAClosure

/-- Swapped-`OP_4P` provability predicate `CProofA A (swA A hPA φ)`, bridging the machine's
swapped-operand codes back to unswapped `CProofA A`. -/
noncomputable def CProofSwA (A : Type*) [L_arith.Structure A] (hPA : A ⊨ PA) (φ : A) : Prop :=
  CProofA A (swA A hPA φ)

section CProofSwAClosure

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem cProofSwA_zero : CProofSwA A hPA (zeroA A) := by
  unfold CProofSwA; rw [pa_swA_zero hPA]; exact cProofA_zero hPA

theorem cProofSwA_axA16 (a d h : A) : CProofSwA A hPA (cAxA16SwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA16SwA hPA]; exact cProofA_axA16 hPA _ _ _

theorem cProofSwA_axA2 (d h : A) : CProofSwA A hPA (cAxA2SwA A d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA2SwA hPA]; exact cProofA_axA2 hPA _ _

theorem cProofSwA_axA5' (a d h : A) : CProofSwA A hPA (cAxA5'SwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxA5'SwA hPA]; exact cProofA_axA5' hPA _ _ _

theorem cProofSwA_axA7 (a d h u : A) : CProofSwA A hPA (cAxA7SwA A a d h u) := by
  unfold CProofSwA; rw [pa_swA_cAxA7SwA hPA]; exact cProofA_axA7_any hPA _ _ _ _

theorem cProofSwA_axG {a d h : A} (had : a ≠ d) (hah : a ≠ h) :
    CProofSwA A hPA (cAxGSwA A a d h) := by
  unfold CProofSwA; rw [pa_swA_cAxGSwA hPA]
  exact cProofA_axG hPA (fun heq => had (pa_swA_inj hPA heq)) (fun heq => hah (pa_swA_inj hPA heq))

theorem cProofSwA_mp {φ ψ : A} (himp : CProofSwA A hPA (cISwA A φ ψ))
    (hφ : CProofSwA A hPA φ) : CProofSwA A hPA ψ := by
  unfold CProofSwA at himp hφ ⊢
  rw [pa_swA_cISwA hPA] at himp
  exact cProofA_mp hPA himp hφ

theorem cProofSwA_gen (d : A) {φ : A} (hφ : CProofSwA A hPA φ) :
    CProofSwA A hPA (cQSwA A d φ) := by
  unfold CProofSwA at hφ ⊢
  rw [pa_swA_cQSwA hPA]
  exact cProofA_gen hPA (swA A hPA d) hφ

theorem pa_definable1_cProofSwA (defined : Definable1 A (CProofA A)) :
    Definable1 A (CProofSwA A hPA) :=
  Definable1.comp_fun (p := CProofA A) (f := swA A hPA) defined (pa_definableFun1_swA hPA)

end CProofSwAClosure

/-! ## 2. Proof-Stack Invariant `CStackAllProofA` & `CStoreProofInv` (Swapped `OP_4P`) -/

/-- `w` is a `pairC`-coded stack whose elements all satisfy `CProofSwA A hPA`. -/
noncomputable def CStackAllProofA (A : Type*) [L_arith.Structure A] (hPA : A ⊨ PA) (w : A) : Prop :=
  ∃ depth sc sd : A,
    betaA A sc sd (zeroA A) = zeroA A ∧
    (∀ j : A, ltA A j depth →
      CProofSwA A hPA (fstC A (betaA A sc sd (succA A j))) ∧
      sndC A (betaA A sc sd (succA A j)) = betaA A sc sd j) ∧
    betaA A sc sd depth = w

/-- Full soundness invariant on `EnumeratorState A`: `t`, `h`, and every element on stack `w` satisfy
`CProofSwA`. -/
noncomputable def CStoreProofInv (A : Type*) [L_arith.Structure A] (hPA : A ⊨ PA) (st : EnumeratorState A) :
    Prop :=
  CProofSwA A hPA st.mem.t ∧ CProofSwA A hPA st.mem.h ∧ CStackAllProofA A hPA st.mem.w

section StoreProofInv

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem cStackAllProofA_zero : CStackAllProofA A hPA (zeroA A) := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A) with ⟨sc, sd, _, h0⟩
  exact ⟨zeroA A, sc, sd, h0, fun j hj => absurd hj (pa_not_lt_zero hPA j), h0⟩

theorem cStackAllProofA_push {f w : A} (hf : CProofSwA A hPA f) (hw : CStackAllProofA A hPA w) :
    CStackAllProofA A hPA (pairC A f w) := by
  rcases hw with ⟨depth, sc, sd, h0, hsteps, hend⟩
  rcases pa_beta_extend hPA sc sd (succA A depth) (pairC A f w) with ⟨sc', sd', hag, hs⟩
  have h0_lt : ltA A (zeroA A) (succA A depth) :=
    (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA depth)
  refine ⟨succA A depth, sc', sd', (hag (zeroA A) h0_lt).trans h0, fun j hj => ?_, hs⟩
  have hj_le : leA A j depth := (pa_lt_succ_iff_le hPA).mp hj
  by_cases hjd : j = depth
  · subst hjd
    rw [hs, hag j hj, hend, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact ⟨hf, rfl⟩
  · have hj_lt : ltA A j depth := (pa_lt_iff_le_and_ne hPA).mpr ⟨hj_le, hjd⟩
    have hsj_lt : ltA A (succA A j) (succA A depth) := by
      rcases hj_lt with ⟨d, hd⟩
      exact (pa_lt_succ_iff_le hPA).mpr ⟨d, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hd]⟩
    rw [hag (succA A j) hsj_lt, hag j hj]
    exact hsteps j hj_lt

theorem cStackAllProofA_pop {w : A} (hw : CStackAllProofA A hPA w) :
    CProofSwA A hPA (fstC A w) ∧ CStackAllProofA A hPA (sndC A w) := by
  rcases hw with ⟨depth, sc, sd, h0, hsteps, hend⟩
  rcases pa_cases hPA depth with rfl | ⟨d', rfl⟩
  · have hw0 : w = zeroA A := hend.symm.trans h0
    have hfst0 : fstC A (zeroA A) = zeroA A := by
      have hp : pairC A (zeroA A) (zeroA A) = zeroA A := (pa_cPair_eq_zero_iff hPA (zeroA A) (zeroA A)).mpr ⟨rfl, rfl⟩
      simpa [hp] using pa_fstC_pairC hPA (zeroA A) (zeroA A)
    have hsnd0 : sndC A (zeroA A) = zeroA A := by
      have hp : pairC A (zeroA A) (zeroA A) = zeroA A := (pa_cPair_eq_zero_iff hPA (zeroA A) (zeroA A)).mpr ⟨rfl, rfl⟩
      simpa [hp] using pa_sndC_pairC hPA (zeroA A) (zeroA A)
    rw [hw0, hfst0, hsnd0]
    exact ⟨cProofSwA_zero hPA, cStackAllProofA_zero hPA⟩
  · have hd'_lt : ltA A d' (succA A d') := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA d')
    rcases hsteps d' hd'_lt with ⟨hfst, hsnd⟩
    rw [hend] at hfst hsnd
    refine ⟨hfst, d', sc, sd, h0, fun j hj => hsteps j ?_, hsnd.symm⟩
    exact pa_lt_trans hPA hj hd'_lt

theorem pa_definable1_cStackAllProofA (defined : Definable1 A (CProofA A)) : Definable1 A (CStackAllProofA A hPA) := by
  let R : A → A → Prop := fun w p =>
    let depth := cFstA A p
    let sc := cFstA A (cSndA A p)
    let sd := cSndA A (cSndA A p)
    betaA A sc sd (zeroA A) = zeroA A ∧
    (∀ j : A, ltA A j depth →
      CProofSwA A hPA (fstC A (betaA A sc sd (succA A j))) ∧
      sndC A (betaA A sc sd (succA A j)) = betaA A sc sd j) ∧
    betaA A sc sd depth = w
  let fdep : A → A := fun u => cFstA A (cSndA A u)
  let fsc : A → A := fun u => cFstA A (cSndA A (cSndA A u))
  let fsd : A → A := fun u => cSndA A (cSndA A (cSndA A u))
  have hfdep : DefinableFun1 A fdep := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfsc : DefinableFun1 A fsc :=
    (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hfsd : DefinableFun1 A fsd :=
    (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA))
  have hbeta0 : DefinableFun1 A (fun u => betaA A (fsc u) (fsd u) (zeroA A)) :=
    pa_definable_beta hPA hfsc hfsd (DefinableFun1.const (zeroA A))
  have hbetad : DefinableFun1 A (fun u => betaA A (fsc u) (fsd u) (fdep u)) :=
    pa_definable_beta hPA hfsc hfsd hfdep
  have hBody : Definable1 A (fun u => R (cFstA A u) (cSndA A u)) := by
    have h1 := Definable1.eq_const_right (c := zeroA A) hbeta0
    have h2 : Definable1 A (fun u => ∀ j : A, ltA A j (fdep u) →
        CProofSwA A hPA (fstC A (betaA A (fsc u) (fsd u) (succA A j))) ∧
        sndC A (betaA A (fsc u) (fsd u) (succA A j)) = betaA A (fsc u) (fsd u) j) := by
      refine Definable1.all (Definable2.of_pair hPA ?_)
      have hu : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
      have hj : DefinableFun1 A (cSndA A) := pa_definableFun1_cSnd hPA
      have hlt : Definable1 A (fun x => ltA A (cSndA A x) (fdep (cFstA A x))) :=
        FiniteDefinable.app₂ definable_lt hj (hfdep.comp hu)
      have hbJ :
        DefinableFun1 A (fun x => betaA A (fsc (cFstA A x)) (fsd (cFstA A x)) (cSndA A x)) :=
        pa_definable_beta hPA (hfsc.comp hu) (hfsd.comp hu) hj
      have hbSJ :
        DefinableFun1 A (fun x => betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))) :=
        pa_definable_beta hPA (hfsc.comp hu) (hfsd.comp hu) (DefinableFun1.succ.comp hj)
      have hcp :
        Definable1 A (fun x => CProofSwA A hPA (fstC A (betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))))) :=
        Definable1.comp_fun (pa_definable1_cProofSwA hPA defined) ((pa_definableFun1_fstC hPA).comp hbSJ)
      have hsn :
        Definable1 A (fun x => sndC A (betaA A (fsc (cFstA A x)) (fsd (cFstA A x))
        (succA A (cSndA A x))) =
          betaA A (fsc (cFstA A x)) (fsd (cFstA A x)) (cSndA A x)) :=
        Definable1.eq_funs ((pa_definableFun1_sndC hPA).comp hbSJ) hbJ
      exact hlt.imp (hcp.and hsn)
    have h3 := Definable1.eq_funs hbetad (pa_definableFun1_cFst hPA)
    exact h1.and (h2.and h3)
  refine Definable1.equiv (q := fun w => ∃ p, R w p) (fun w => ?_) (pa_definable1_ex (R := R) hPA hBody)
  constructor
  · rintro ⟨depth, sc, sd, h0, hsteps, hend⟩
    refine ⟨cPairA A depth (cPairA A sc sd), ?_⟩
    simp only [R, cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨h0, hsteps, hend⟩
  · rintro ⟨p, h0, hsteps, hend⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), h0, hsteps, hend⟩

theorem cStoreProofInv_init : CStoreProofInv A hPA (initialState (arithmeticOperations A)) :=
  ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, cStackAllProofA_zero hPA⟩

private theorem pa_add_eq_one_cases {x y : A} (h : addA A x y = ofNatA A 1) :
    x = ofNatA A 1 ∨ y = ofNatA A 1 := by
  rcases pa_cases hPA x with rfl | ⟨x', rfl⟩
  · right; rwa [pa_zero_add hPA] at h
  · left
    rw [pa_succ_add hPA] at h
    have hxy0 : addA A x' y = zeroA A := (basicLaws_of_model hPA).succ_inj h
    have hx'0 : x' = zeroA A := ((pa_add_eq_zero_iff hPA).mp hxy0).1
    rw [hx'0]; rfl

/-- A raw `stepCommand` step preserves the proof invariant, and yields `CInconsistentA A` on `none`.
-/
theorem cStoreProofInv_stepCmd {m : Memory A} (ht : CProofSwA A hPA m.t) (hh : CProofSwA A hPA m.h)
    (hw : CStackAllProofA A hPA m.w) (cmd : Command A) :
    match stepCommand (arithmeticOperations A) ⟨[]⟩ cmd m with
    | none => CInconsistentA A
    | some m' => CProofSwA A hPA m'.t ∧ CProofSwA A hPA m'.h ∧ CStackAllProofA A hPA m'.w := by
  classical
  cases cmd with
  | shift =>
    simp only [stepCommand, arithmeticOperations]
    by_cases hsum : addA A m.t m.h = ofNatA A 1
    · simp only [hsum, ↓reduceIte]
      rcases pa_add_eq_one_cases hPA hsum with ht1 | hh1
      · unfold CInconsistentA; unfold CProofSwA at ht; rw [ht1, pa_swA_one hPA] at ht; exact ht
      · unfold CInconsistentA; unfold CProofSwA at hh; rw [hh1, pa_swA_one hPA] at hh; exact hh
    · simp only [hsum, ↓reduceIte]
      rcases cStackAllProofA_pop hPA hw with ⟨hfst, hsnd⟩
      exact ⟨hh, hfst, hsnd⟩
  | mp x =>
    simp only [stepCommand]
    by_cases hmp : m.h = cISwA A m.t (addA A m.d x)
    · simp only [hmp, ↓reduceIte]
      have hv : CProofSwA A hPA (addA A m.d x) :=
        cProofSwA_mp hPA (by rwa [← hmp]) ht
      exact ⟨hv, cProofSwA_zero hPA, cStackAllProofA_push hPA (cProofSwA_zero hPA) hw⟩
    · simp only [hmp, ↓reduceIte]
      exact ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, hw⟩
  | ax a x y =>
    simp only [stepCommand, arithmeticOperations]
    set d2 := addA A m.d x
    set h2 := addA A m.h y
    have hw0 := cStackAllProofA_push hPA ht hw
    have hw1 := cStackAllProofA_push hPA (cProofSwA_gen hPA m.d hh) hw0
    have hw2 := cStackAllProofA_push hPA (cProofSwA_axA7 hPA a d2 h2 m.d) hw1
    have hw3 := cStackAllProofA_push hPA (cProofSwA_axA2 hPA d2 h2) hw2
    have hw4 := cStackAllProofA_push hPA (cProofSwA_axA5' hPA a d2 h2) hw3
    have hw5 := cStackAllProofA_push hPA (cProofSwA_axA16 hPA a d2 h2) hw4
    have ht' : CProofSwA A hPA (if a ≠ d2 ∧ a ≠ h2 then cAxGSwA A a d2 h2 else zeroA A) := by
      by_cases hne : a ≠ d2 ∧ a ≠ h2
      · rw [ite_eq_left hne]; exact cProofSwA_axG hPA hne.1 hne.2
      · rw [ite_eq_right hne]; exact cProofSwA_zero hPA
    exact ⟨ht', cProofSwA_zero hPA, hw5⟩


theorem cStoreProofInv_stepPl {m : Memory A} (ht : CProofSwA A hPA m.t) (hh : CProofSwA A hPA m.h)
    (hw : CStackAllProofA A hPA m.w) (code : A) :
    match stepWord (arithmeticOperations A) ⟨[]⟩ code m with
    | none => CInconsistentA A
    | some (_, m') => CProofSwA A hPA m'.t ∧ CProofSwA A hPA m'.h ∧ CStackAllProofA A hPA m'.w := by
  classical
  unfold stepWord
  cases decoded : decodeStep (arithmeticOperations A) code with
  | mk cmd tail =>
    dsimp only
    have key := cStoreProofInv_stepCmd hPA ht hh hw cmd
    cases run : stepCommand (arithmeticOperations A) ⟨[]⟩ cmd m with
    | none => rw [run] at key; exact key
    | some out =>
      rw [run] at key
      cases cmd with
      | shift | mp => exact key
      | ax a x y =>
        simp only [Option.map_some, parsedOutput, arithmeticOperations]
        split
        · exact ⟨cProofSwA_zero hPA, cProofSwA_zero hPA, key.2.2⟩
        · exact key

/-- Every `stepEnumerator` preserves `CStoreProofInv` on `some st'`, and yields `CInconsistentA A` on
`none`. -/
theorem cStoreProofInv_step {st : EnumeratorState A} (hinv : CStoreProofInv A hPA st) :
    match stepEnumerator (arithmeticOperations A) ⟨[]⟩ st with
    | none => CInconsistentA A
    | some st' => CStoreProofInv A hPA st' := by
  classical
  rcases hinv with ⟨ht, hh, hw⟩
  have key := cStoreProofInv_stepPl hPA ht hh hw
    (if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1))
  simp only [stepEnumerator, arithmeticOperations]
  cases hc : stepWord (arithmeticOperations A) ⟨[]⟩ (if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)) st.mem with
  | none => rw [hc] at key; exact key
  | some res =>
    rcases res with ⟨pl', m'⟩
    rw [hc] at key
    exact key

/-- Every `some` step of `stepEnumerator` strictly changes `(np, pl)`, hence `st' ≠ st`. -/
theorem cEnumStepA_ne_of_some {st st' : EnumeratorState A} (h : stepEnumerator (arithmeticOperations A) ⟨[]⟩ st = some st') :
    st'.np ≠ st.np ∨ st'.pl ≠ st.pl := by
  classical
  simp only [stepEnumerator, arithmeticOperations] at h
  cases hstep :
    stepWord (arithmeticOperations A) ⟨[]⟩ (if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)) st.mem with
  | none => simp [hstep] at h
  | some res =>
    rcases res with ⟨pl', mem'⟩
    have hle := pa_stepWord_tail_le hPA hstep
    simp only [hstep, Option.map_some, Option.some.injEq] at h
    subst h
    dsimp only
    by_cases hpl : st.pl = zeroA A
    · left
      rw [ite_eq_left hpl]
      intro heq
      have hlt : ltA A st.np (succA A st.np) :=
        ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
      rw [heq] at hlt
      exact pa_lt_irrefl hPA _ hlt
    · right
      rw [ite_eq_right hpl] at hle
      have hpos : ltA A (zeroA A) st.pl :=
        (pa_lt_iff_le_and_ne hPA).mpr ⟨pa_zero_le hPA st.pl, fun h => hpl h.symm⟩
      have hsub_lt : ltA A (subA A st.pl (ofNatA A 1)) st.pl := by
        have h1_le : leA A (ofNatA A 1) st.pl := by
          rcases hpos with ⟨w, hw⟩
          exact ⟨w, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, ← hw,
            pa_zero_add hPA]⟩
        exact pa_sub_lt_self hPA h1_le ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1))
      have hlt := pa_lt_of_le_of_lt hPA hle hsub_lt
      intro heq
      rw [heq] at hlt
      exact pa_lt_irrefl hPA _ hlt

end StoreProofInv

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
