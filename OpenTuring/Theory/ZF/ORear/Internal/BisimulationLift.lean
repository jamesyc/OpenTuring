/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.BisimulationRenaming

/-! Lift the bisimulation laws into an arbitrary arithmetic model. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Theory.ZF.ORear.Internal.Hull
open OpenTuring.Arithmetic.Model

section BisimKitLift

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaToA_not (φ : FOFormula) :
    foFormulaToA (FOFormula.not φ) = (fNegA (foFormulaToA φ) : PAM M) := rfl

private theorem foFormulaToA_and (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.and φ ψ) = (fAndA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_or (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.or φ ψ) = (fOrA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_iff (φ ψ : FOFormula) :
    foFormulaToA (FOFormula.iff φ ψ) = (fIffA (foFormulaToA φ) (foFormulaToA ψ) : PAM M) := rfl

private theorem foFormulaToA_ex (x : ℕ) (φ : FOFormula) :
    foFormulaToA (FOFormula.ex x φ) = (fExA (x : PAM M) (foFormulaToA φ) : PAM M) := rfl

private theorem foFormulaToA_foEmpty (e : ℕ) :
    foFormulaToA (foEmpty e) = (foEmptyA (e : PAM M) : PAM M) := by
  simp only [foEmpty, foEmptyA, ClassicalProof.MembershipTemplates.empty,
    foFormulaToA, FOFormula.not, fNegA, Nat.cast_add, Nat.cast_one]

private theorem foFormulaToA_foSingM (w x : ℕ) :
    foFormulaToA (foSingM w x) = (foSingMA (w : PAM M) (x : PAM M) : PAM M) := by
  simp only [foSingM, foSingMA, ClassicalProof.MembershipTemplates.singleton,
    foFormulaToA, FOFormula.iff, FOFormula.and, FOFormula.not,
    fIffA, fAndA, fNegA, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foPairM (p x y : ℕ) :
    foFormulaToA (foPairM p x y) = (foPairMA (p : PAM M) (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foPairM, foPairMA, ClassicalProof.MembershipTemplates.pair,
    foFormulaToA, FOFormula.iff, FOFormula.and, FOFormula.or, FOFormula.not,
    fIffA, fAndA, fOrA, fNegA, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foKPairM (p x y : ℕ) :
    foFormulaToA (foKPairM p x y) = (foKPairMA (p : PAM M) (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foKPairM, foKPairMA, ClassicalProof.MembershipTemplates.kuratowskiPair,
    foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foSingM, foFormulaToA_foPairM, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foMemS (x y : ℕ) :
    foFormulaToA (foMemS x y) = (foMemSA (x : PAM M) (y : PAM M) : PAM M) := by
  rw [foMemS, foMemSA, foFormulaToA_ex, foFormulaToA_and, foFormulaToA_foSingM]
  simp only [ClassicalProof.MembershipTemplates.singletonMembership, foFormulaToA,
    Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foPairIn (r a b : ℕ) :
    foFormulaToA (foPairIn r a b) = (foPairInA (r : PAM M) (a : PAM M) (b : PAM M) : PAM M) := by
  simp only [foPairIn, foPairInA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foKPairM, foFormulaToA_foMemS, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem foFormulaToA_foIsBisimV (r a b u v : ℕ) :
    foFormulaToA (foIsBisimV r a b u v) =
      (foIsBisimVA (r : PAM M) (a : PAM M) (b : PAM M) (u : PAM M) (v : PAM M) : PAM M) := by
  simp only [foIsBisimV, foIsBisimVA,
    foFormulaToA_foPairIn, foFormulaToA_foMemS, foFormulaToA,
    FOFormula.ex, FOFormula.and, FOFormula.not, fExA, fAndA, fNegA]

private theorem foFormulaToA_foIsBisim (r : ℕ) :
    foFormulaToA (foIsBisim r) = (foIsBisimA (r : PAM M) : PAM M) := by
  simp only [foIsBisim, foIsBisimA, foFormulaToA_foIsBisimV, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]

theorem foFormulaToA_foBisim (x y : ℕ) :
    foFormulaToA (foBisim x y) = (foBisimA (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foBisim, foBisimA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foIsBisim, foFormulaToA_foPairIn, Nat.cast_add, Nat.cast_one, max_natCast]

theorem foFormulaToA_foMemQ (x y : ℕ) :
    foFormulaToA (foMemQ x y) = (foMemQA (x : PAM M) (y : PAM M) : PAM M) := by
  simp only [foMemQ, foMemQA, foFormulaToA_ex, foFormulaToA_and,
    foFormulaToA_foMemS, foFormulaToA_foBisim, Nat.cast_add, Nat.cast_one, max_natCast]

private theorem rEval_swap1 (a b v : PAM M) :
    rEval (rSwapsA (fConsA (mPair a b) 0)) v = swap1A a b v := by
  simp [rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair]

private theorem rename_swap1 (a b φ : PAM M) (hd : NDProvA (CGB2AxNoPredA (M := M)) 0 φ) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (renameA (rSwapsA (fConsA (mPair a b) 0)) φ) := by
  simpa using ndProvA_rename_cgb2NoPred (rSwapsA (fConsA (mPair a b) 0)) 0 φ hd

private theorem rEval_blockSwap3_lt {K : PAM M} (h3 : (3 : PAM M) ≤ K) {v : PAM M} (hv : v < 3) :
    rEval (rBlockSwapA 3 0 K) v = K + v := by
  rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using h3),
    ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
  have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
  rw [hv0]

private theorem rEval_blockSwap2_lt {K : PAM M} (h2 : (2 : PAM M) ≤ K) {v : PAM M} (hv : v < 2) :
    rEval (rBlockSwapA 2 0 K) v = K + v := by
  rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using h2),
    ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
  have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
  rw [hv0]

private theorem swap1A_self_left (a b : PAM M) : swap1A a b a = b := by simp [swap1A]

private theorem swap1A_ne {a b v : PAM M} (h1 : v ≠ a) (h2 : v ≠ b) : swap1A a b v = v := by
  simp [swap1A, h1, h2]

theorem foBisimA_refl (x : PAM M) : NDProvA (CGB2AxNoPredA (M := M)) 0 (foBisimA x x) := by
  have h0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (foBisimA (0 : PAM M) 0) := by
    simpa only [ctxToA, foFormulaToA_foBisim, Nat.cast_zero] using
      nd_cgb2_to_ndProvA (M := M) ((bisimKit SOps.sOpsKit).refl [] 0)
  have hr := rename_swap1 0 x (foBisimA 0 0) h0
  have heq := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) (rSwapsA (fConsA (mPair 0 x) 0)) 0 0
  rw [rEval_swap1, swap1A_self_left] at heq
  exact ndProvA_impE (ndProvA_iffE1 heq) hr

private theorem rename_01_to_xy {P : PAM M → PAM M → PAM M}
    (hRen : ∀ r x y : PAM M,
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA r (P x y)) (P (rEval r x) (rEval r y))))
    (h01 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P 0 1)) (x y : PAM M) (hxy : x ≠ y) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y) := by
  let K := max x y + 10
  have h2K : (2 : PAM M) ≤ K :=
    le_trans (by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr (by decide : 2 ≤ 10))
      (by simpa only [zero_add] using add_le_add_pam (zero_le_pam (max x y)) (le_refl (10 : PAM M)))
  have hKx : K ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hKy : K ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hK1x : K + 1 ≠ x :=
    ne_of_gt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _
    (by decide : 0 < 10))) (le_of_lt (lt_succ_self_pam K)))
  have hK1y : K + 1 ≠ y :=
    ne_of_gt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_pos_pam _
    (by decide : 0 < 10))) (le_of_lt (lt_succ_self_pam K)))
  have hKK1 : K ≠ K + 1 := ne_of_lt (lt_succ_self_pam K)
  have s0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P K (K + 1)) := by
    have hr := ndProvA_rename_cgb2NoPred (rBlockSwapA 2 0 K) 0 (P 0 1) h01
    rw [ctxMapRenameA_zero] at hr
    have he := hRen (rBlockSwapA 2 0 K) 0 1
    have hv0 : rEval (rBlockSwapA 2 0 K) 0 = K := by
      have h :=
        rEval_blockSwap2_lt h2K
        (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 2))
      rwa [add_zero] at h
    have hv1 : rEval (rBlockSwapA 2 0 K) 1 = K + 1 :=
      rEval_blockSwap2_lt h2K
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 2))
    rw [hv0, hv1] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x (K + 1)) := by
    have hr := rename_swap1 K x (P K (K + 1)) s0
    have he := hRen (rSwapsA (fConsA (mPair K x) 0)) K (K + 1)
    rw [rEval_swap1, swap1A_self_left, rEval_swap1, swap1A_ne hKK1.symm hK1x] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s2 := rename_swap1 (K + 1) y (P x (K + 1)) s1
  have he2 := hRen (rSwapsA (fConsA (mPair (K + 1) y) 0)) x (K + 1)
  rw [rEval_swap1, swap1A_ne hK1x.symm hxy, rEval_swap1, swap1A_self_left] at he2
  exact ndProvA_impE (ndProvA_iffE1 he2) s2

private theorem rename_012_to_xyz {P : PAM M → PAM M → PAM M → PAM M}
    (hRen : ∀ r x y z : PAM M,
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA r (P x y z)) (P (rEval r x) (rEval r y)
      (rEval r z))))
    (h012 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P 0 1 2))
    (x y z : PAM M) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y z) := by
  let K := max x (max y z) + 10
  have h3K : (3 : PAM M) ≤ K :=
    le_trans (by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr (by decide : 3 ≤ 10))
      (by
        simpa only [zero_add] using add_le_add_pam (zero_le_pam (max x (max y z)))
          (le_refl (10 : PAM M)))
  have hKx : K ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
  have hKy : K ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide : 0 < 10)))
  have hKz : K ≠ z :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide : 0 < 10)))
  have hK1x : K + 1 ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
    (lt_succ_self_pam K))
  have hK1y : K + 1 ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_succ_self_pam K))
  have hK1z : K + 1 ≠ z :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_succ_self_pam K))
  have hK2x : K + 2 ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide : 0 < 10)))
    (lt_add_pos_pam K (by decide : 0 < 2)))
  have hK2y : K + 2 ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_add_pos_pam K (by decide : 0 < 2)))
  have hK2z : K + 2 ≠ z :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_add_pos_pam _ (by decide : 0 < 10))) (lt_add_pos_pam K (by decide : 0 < 2)))
  have hKK1 : K ≠ K + 1 := ne_of_lt (lt_succ_self_pam K)
  have hKK2 : K ≠ K + 2 := ne_of_lt (lt_add_pos_pam K (by decide : 0 < 2))
  have hK1K2 : K + 1 ≠ K + 2 :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl K) (by
    decide : 1 < 2))
  have s0 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P K (K + 1) (K + 2)) := by
    have hr := ndProvA_rename_cgb2NoPred (rBlockSwapA 3 0 K) 0 (P 0 1 2) h012
    rw [ctxMapRenameA_zero] at hr
    have he := hRen (rBlockSwapA 3 0 K) 0 1 2
    have hv0 : rEval (rBlockSwapA 3 0 K) 0 = K := by
      have h :=
        rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 3))
      rwa [add_zero] at h
    have hv1 : rEval (rBlockSwapA 3 0 K) 1 = K + 1 :=
      rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3))
    have hv2 : rEval (rBlockSwapA 3 0 K) 2 = K + 2 :=
      rEval_blockSwap3_lt h3K
        (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3))
    rw [hv0, hv1, hv2] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x (K + 1) (K + 2)) := by
    have hr := rename_swap1 K x (P K (K + 1) (K + 2)) s0
    have he := hRen (rSwapsA (fConsA (mPair K x) 0)) K (K + 1) (K + 2)
    rw [rEval_swap1, swap1A_self_left, rEval_swap1, swap1A_ne hKK1.symm hK1x,
      rEval_swap1, swap1A_ne hKK2.symm hK2x] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s2 : NDProvA (CGB2AxNoPredA (M := M)) 0 (P x y (K + 2)) := by
    have hr := rename_swap1 (K + 1) y (P x (K + 1) (K + 2)) s1
    have he := hRen (rSwapsA (fConsA (mPair (K + 1) y) 0)) x (K + 1) (K + 2)
    rw [rEval_swap1, swap1A_ne hK1x.symm hxy, rEval_swap1, swap1A_self_left,
      rEval_swap1, swap1A_ne hK1K2.symm hK2y] at he
    exact ndProvA_impE (ndProvA_iffE1 he) hr
  have s3 := rename_swap1 (K + 2) z (P x y (K + 2)) s2
  have he3 := hRen (rSwapsA (fConsA (mPair (K + 2) z) 0)) x y (K + 2)
  rw [rEval_swap1, swap1A_ne hK2x.symm hxz, rEval_swap1, swap1A_ne hK2y.symm hyz,
    rEval_swap1, swap1A_self_left] at he3
  exact ndProvA_impE (ndProvA_iffE1 he3) s3

theorem foBisimA_symm (x y : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (foBisimA y x)) := by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_hyp (ctxMemA_head _ 0))
  · have h01 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (foBisimA 1 0)) := by
      have d :=
        nd_cgb2_to_ndProvA (M := M) (ND.impI ((bisimKit SOps.sOpsKit).symm
        [foBisim 0 1] 0 1 ND.hyp0))
      simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, Nat.cast_zero, Nat.cast_one] using d
    refine rename_01_to_xy (P := fun a b ↦ fImpA (foBisimA a b) (foBisimA b a)) (fun r a b ↦
      ?_) h01 x y hxy
    rw [renameA_imp]
    exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b) (ndProvA_foBisimA_rename _ r b a)

theorem foBisimA_b7 (x y : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA x (foBisimA x y)) := by
  by_cases hxy : x = y
  · subst hxy
    refine ndProvA_exI (hasBoundA_foBisimA_of_le (le_max_left x x)) (hasBoundA_foBisimA_of_le
      (le_max_left x x)) ?_
    rw [substA_self]
    exact foBisimA_refl x
  · have h01 :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fEqA 0 1) (fIffA (foBisimA 0 1) (foBisimA 1 1))) :=
      by
      have d :=
        nd_cgb2_to_ndProvA (M := M) (ND.impI ((bisimKit SOps.sOpsKit).bisim_congr
        [.eq 0 1] 0 1 1 1 ND.hyp0 (.eqRefl 1)))
      rw [ctxToA, foFormulaToA, foFormulaToA_iff, foFormulaToA_foBisim, foFormulaToA_foBisim] at d
      dsimp only [foFormulaToA] at d
      simpa only [Nat.cast_zero, Nat.cast_one] using d
    have hcongr :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (fEqA x y) (fIffA (foBisimA x y) (foBisimA y y))) :=
      by
      refine rename_01_to_xy (P := fun a b ↦ fImpA (fEqA a b) (fIffA (foBisimA a b) (foBisimA b b)))
        (fun r a b ↦ ?_) h01 x y hxy
      rw [renameA_imp, renameA_eq, renameA_iff]
      exact ndProvA_impCongr (ndProvA_iffRefl _ 0 _)
        (ndProvA_iffCongr (ndProvA_foBisimA_rename _ r a b) (ndProvA_foBisimA_rename _ r b b))
    have hbody : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (fEqA x y) 0) (fExA x (foBisimA x y)) :=
      by
      have heqv :=
        ndProvA_impE (ndProvA_weaken_nil (fConsA (fEqA x y) 0) hcongr) (ndProvA_hyp
        (ctxMemA_head _ 0))
      have hb : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (fEqA x y) 0) (foBisimA x y) :=
        ndProvA_impE (ndProvA_iffE2 heqv) (ndProvA_weaken_nil _ (foBisimA_refl y))
      refine ndProvA_exI (hasBoundA_foBisimA_of_le (le_max_left _ _)) (hasBoundA_foBisimA_of_le
        (le_max_left _ _)) ?_
      rwa [substA_self]
    have hfx : hasFreeA x (fExA x (foBisimA x y)) = 0 := by
      simp [hasFreeA_ex, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA]
    exact ndProvA_exE (ctxFreshA_zero x) hfx (ndProvA_b7 _ 0 x y) hbody

theorem foBisimA_trans (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foBisimA x z)
      (foBisimA y z))) := by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hyz : y = z
    · subst hyz; exact ndProvA_impI (ndProvA_impI (ndProvA_weaken_nil _ (foBisimA_refl y)))
    · by_cases hxz : x = z
      · subst hxz
        refine ndProvA_impI (ndProvA_impI ?_)
        exact ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm x y)) (ndProvA_hyp (ctxMemA_tail
          (ctxMemA_head _ 0)))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foBisimA 0 2)
          (foBisimA 1 2))) := by
          have d := nd_cgb2_to_ndProvA (M := M) (ND.impI (ND.impI
            ((bisimKit SOps.sOpsKit).trans [foBisim 0 2, foBisim 0 1] 1 0 2
              ((bisimKit SOps.sOpsKit).symm [foBisim 0 2, foBisim 0 1] 0 1 ND.hyp1) ND.hyp0)))
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foBisimA a c) (foBisimA b c)))
          (fun r a b c ↦ ?_) h012 x y z hxy hxz hyz
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foBisimA_rename _ r a c) (ndProvA_foBisimA_rename _ r b c))

theorem foMemQA_congrL (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foMemQA x z) (foMemQA y z))) :=
      by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hxz : x = z
    · subst hxz
      have h01 :
        NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 0)
        (foMemQA 1 0))) := by
        have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 0).imp (foMemQ 1 0))) :=
          ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
        have d := nd_cgb2_to_ndProvA (M := M) d0
        simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero,
          Nat.cast_one] using d
      refine rename_01_to_xy (P := fun a b ↦
        fImpA (foBisimA a b) (fImpA (foMemQA a a) (foMemQA b a)))
        (fun r a b ↦ ?_) h01 x y hxy
      rw [renameA_imp, renameA_imp]
      exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
        (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a a) (ndProvA_foMemQA_rename _ r b a))
    · by_cases hyz : y = z
      · subst hyz
        have h01 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 1)
          (foMemQA 1 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 1).imp (foMemQ 1 1))) :=
            ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one] using d
        refine rename_01_to_xy (P := fun a b ↦
          fImpA (foBisimA a b) (fImpA (foMemQA a b) (foMemQA b b)))
          (fun r a b ↦ ?_) h01 x y hxy
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a b) (ndProvA_foMemQA_rename _ r b b))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 2)
          (foMemQA 1 2))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 2).imp (foMemQ 1 2))) :=
            ND.impI (ND.impI (memQ_congrL (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foMemQA a c) (foMemQA b c)))
          (fun r a b c ↦ ?_) h012 x y z hxy hxz hyz
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a c) (ndProvA_foMemQA_rename _ r b c))

theorem foMemQA_congrR (x y z : PAM M) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA x y) (fImpA (foMemQA z x) (foMemQA z y))) :=
      by
  by_cases hxy : x = y
  · subst hxy; exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · by_cases hzx : z = x
    · subst hzx
      have h01 :
        NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 0 0)
        (foMemQA 0 1))) := by
        have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 0 0).imp (foMemQ 0 1))) :=
          ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
        have d := nd_cgb2_to_ndProvA (M := M) d0
        simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero,
          Nat.cast_one] using d
      refine rename_01_to_xy (P := fun a b ↦
        fImpA (foBisimA a b) (fImpA (foMemQA a a) (foMemQA a b)))
        (fun r a b ↦ ?_) h01 z y hxy
      rw [renameA_imp, renameA_imp]
      exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
        (ndProvA_impCongr (ndProvA_foMemQA_rename _ r a a) (ndProvA_foMemQA_rename _ r a b))
    · by_cases hzy : z = y
      · subst hzy
        have h01 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 1 0)
          (foMemQA 1 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 1 0).imp (foMemQ 1 1))) :=
            ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one] using d
        refine rename_01_to_xy (P := fun a b ↦
          fImpA (foBisimA a b) (fImpA (foMemQA b a) (foMemQA b b)))
          (fun r a b ↦ ?_) h01 x z hxy
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r b a) (ndProvA_foMemQA_rename _ r b b))
      · have h012 :
          NDProvA (CGB2AxNoPredA (M := M)) 0 (fImpA (foBisimA 0 1) (fImpA (foMemQA 2 0)
          (foMemQA 2 1))) := by
          have d0 : ND CGB2Ax [] ((foBisim 0 1).imp ((foMemQ 2 0).imp (foMemQ 2 1))) :=
            ND.impI (ND.impI (memQ_congrR (bisimKit SOps.sOpsKit) ND.hyp1 ND.hyp0))
          have d := nd_cgb2_to_ndProvA (M := M) d0
          simpa only [ctxToA, foFormulaToA, foFormulaToA_foBisim, foFormulaToA_foMemQ,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using d
        refine rename_012_to_xyz (P := fun a b c ↦
          fImpA (foBisimA a b) (fImpA (foMemQA c a) (foMemQA c b)))
          (fun r a b c ↦ ?_) h012 x y z hxy (Ne.symm hzx) (Ne.symm hzy)
        rw [renameA_imp, renameA_imp]
        exact ndProvA_impCongr (ndProvA_foBisimA_rename _ r a b)
          (ndProvA_impCongr (ndProvA_foMemQA_rename _ r c a) (ndProvA_foMemQA_rename _ r c b))

end BisimKitLift

end OpenTuring.Theory.ZF.ORear.Internal
