/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.PredicateFree

/-! Renaming invariance of the internal bisimulation formulas. -/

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

section BisimRename

variable {M : Type} [PAStructure M] [PAModel M]

private theorem ndProvA_all_alpha_iff {Ax : PAM M → Prop} {x₁ x₂ φ₁ φ₂ : PAM M}
    (hb1 : hasBoundA x₁ φ₁ = 0) (hb2 : hasBoundA x₂ φ₂ = 0)
    (hy : ∀ y : PAM M, freshVarA φ₁ < y → freshVarA φ₂ < y →
      NDProvA Ax 0 (fIffA (substA x₁ y φ₁) (substA x₂ y φ₂))) :
    NDProvA Ax 0 (fIffA (fAllA x₁ φ₁) (fAllA x₂ φ₂)) := by
  let y := max (freshVarA φ₁) (freshVarA φ₂) + 1
  have hy1 : freshVarA φ₁ < y := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
  have hy2 : freshVarA φ₂ < y := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
  have hu1 : usesVarA y φ₁ = 0 := usesVarA_eq_zero_of_ge (le_of_lt hy1)
  have hu2 : usesVarA y φ₂ = 0 := usesVarA_eq_zero_of_ge (le_of_lt hy2)
  have ha1 := ndProvA_alphaRename (Ax := Ax) 0 x₁ y φ₁ hb1 (hasBoundA_eq_zero_of_usesVarA hu1) hu1
  have ha2 := ndProvA_alphaRename (Ax := Ax) 0 x₂ y φ₂ hb2 (hasBoundA_eq_zero_of_usesVarA hu2) hu2
  exact ndProvA_iffTrans ha1
    (ndProvA_iffTrans (ndProvA_allCongr (ctxFreshA_zero y) (hy y hy1 hy2)) (ndProvA_iffSym ha2))

private theorem ndProvA_ex_alpha_iff {Ax : PAM M → Prop} {x₁ x₂ φ₁ φ₂ : PAM M}
    (hb1 : hasBoundA x₁ φ₁ = 0) (hb2 : hasBoundA x₂ φ₂ = 0)
    (hy : ∀ y : PAM M, freshVarA φ₁ < y → freshVarA φ₂ < y →
      NDProvA Ax 0 (fIffA (substA x₁ y φ₁) (substA x₂ y φ₂))) :
    NDProvA Ax 0 (fIffA (fExA x₁ φ₁) (fExA x₂ φ₂)) := by
  refine ndProvA_negCongr (ndProvA_all_alpha_iff ?_ ?_ fun y hy1 hy2 ↦ ?_)
  · simp [hasBoundA_neg, hb1]
  · simp [hasBoundA_neg, hb2]
  · rw [freshVarA_neg] at hy1 hy2
    rw [substA_neg, substA_neg]
    exact ndProvA_negCongr (hy y hy1 hy2)

private theorem foSingMA_any_iff (Ax : PAM M → Prop) (z w x : PAM M)
    (hzw : z ≠ w) (hzx : z ≠ x) :
    NDProvA Ax 0 (fIffA (fAllA z (fIffA (fMemA z w) (fEqA z x))) (foSingMA w x)) := by
  have hz'w : max w x + 1 ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hz'x : max w x + 1 ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  refine ndProvA_all_alpha_iff (by simp [hasBoundA_iff])
    (by simp [hasBoundA_iff]) fun u _ _ ↦ ?_
  simp only [substA_iff, substA_mem, substA_eq, ↓reduceIte, hzw.symm, hzx.symm, hz'w.symm,
    hz'x.symm]
  exact ndProvA_iffRefl Ax 0 _

private theorem foPairMA_any_iff (Ax : PAM M → Prop) (z p x y : PAM M)
    (hzp : z ≠ p) (hzx : z ≠ x) (hzy : z ≠ y) :
    NDProvA Ax 0 (fIffA (fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y))))
      (foPairMA p x y)) := by
  have hz'p : max p (max x y) + 1 ≠ p :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hz'x : max p (max x y) + 1 ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hz'y : max p (max x y) + 1 ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine ndProvA_all_alpha_iff (by simp [hasBoundA_iff, hasBoundA_or])
    (by simp [hasBoundA_iff, hasBoundA_or]) fun u _ _ ↦ ?_
  simp only [substA_iff, substA_or, substA_mem, substA_eq,
    ↓reduceIte, hzp.symm, hzx.symm, hzy.symm, hz'p.symm, hz'x.symm, hz'y.symm]
  exact ndProvA_iffRefl Ax 0 _

theorem ndProvA_foSingMA_rename (Ax : PAM M → Prop) (r w x : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foSingMA w x)) (foSingMA (rEval r w) (rEval r x))) := by
  let z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  simpa only [foSingMA, renameA_all, renameA_iff, renameA_mem, renameA_eq] using
    foSingMA_any_iff Ax (rEval r z) (rEval r w) (rEval r x)
      ((rEval_inj r).ne hzw) ((rEval_inj r).ne hzx)

theorem ndProvA_foPairMA_rename (Ax : PAM M → Prop) (r p x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foPairMA p x y)) (foPairMA (rEval r p) (rEval r x)
      (rEval r y))) := by
  let z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  simpa only [foPairMA, renameA_all, renameA_iff, renameA_or, renameA_mem, renameA_eq] using
    foPairMA_any_iff Ax (rEval r z) (rEval r p) (rEval r x) (rEval r y)
      ((rEval_inj r).ne hzp) ((rEval_inj r).ne hzx) ((rEval_inj r).ne hzy)

private theorem ndProvA_substA_foSingMA (Ax : PAM M → Prop) (u v w x : PAM M)
    (hv : max w x + 1 < v) :
    NDProvA Ax 0 (fIffA (substA u v (foSingMA w x))
      (foSingMA (if w = u then v else w) (if x = u then v else x))) := by
  let z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  rw [show foSingMA w x = fAllA z (fIffA (fMemA z w) (fEqA z x)) from rfl]
  by_cases huz : u = z
  · subst huz
    rw [substA_all, ite_eq_left rfl, ite_eq_right hzw.symm, ite_eq_right hzx.symm]
    exact ndProvA_iffRefl Ax 0 _
  · have hvz : z ≠ v := ne_of_lt hv
    simp only [substA_all, ite_eq_right (Ne.symm huz), substA_iff, substA_mem, substA_eq]
    refine foSingMA_any_iff Ax z _ _ ?_ ?_
    · split_ifs <;> [exact hvz; exact hzw]
    · split_ifs <;> [exact hvz; exact hzx]

private theorem ndProvA_substA_foPairMA (Ax : PAM M → Prop) (u v p x y : PAM M)
    (hv : max p (max x y) + 1 < v) :
    NDProvA Ax 0 (fIffA (substA u v (foPairMA p x y))
      (foPairMA (if p = u then v else p) (if x = u then v else x) (if y = u then v else y))) := by
  let z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  rw [show foPairMA p x y = fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y))) from rfl]
  by_cases huz : u = z
  · subst huz
    rw [substA_all, ite_eq_left rfl, ite_eq_right hzp.symm, ite_eq_right hzx.symm,
      ite_eq_right hzy.symm]
    exact ndProvA_iffRefl Ax 0 _
  · have hvz : z ≠ v := ne_of_lt hv
    simp only [substA_all, ite_eq_right (Ne.symm huz), substA_iff, substA_or, substA_mem, substA_eq]
    refine foPairMA_any_iff Ax z _ _ _ ?_ ?_ ?_
    · split_ifs <;> [exact hvz; exact hzp]
    · split_ifs <;> [exact hvz; exact hzx]
    · split_ifs <;> [exact hvz; exact hzy]

private theorem hasBoundA_foSingMA_of_lt {v w x : PAM M} (hv : v ≤ max w x) :
    hasBoundA v (foSingMA w x) = 0 := by
  have hne : v ≠ max w x + 1 := ne_of_lt (lt_of_le_of_lt hv (lt_succ_self_pam _))
  simp [foSingMA, hasBoundA_all, hasBoundA_iff, bOrA, bEqA, hne]

private theorem hasBoundA_foPairMA_of_lt {v p x y : PAM M} (hv : v ≤ max p (max x y)) :
    hasBoundA v (foPairMA p x y) = 0 := by
  have hne : v ≠ max p (max x y) + 1 := ne_of_lt (lt_of_le_of_lt hv (lt_succ_self_pam _))
  simp [foPairMA, hasBoundA_all, hasBoundA_iff, hasBoundA_or, bOrA, bEqA, hne]

theorem add_lt_add_nat_pam {a b : PAM M} {m n : ℕ} (hab : a ≤ b) (hmn : m < n) :
    a + (m : PAM M) < b + (n : PAM M) := by
  refine lt_of_lt_of_le (lt_succ_self_pam (a + (m : PAM M))) ?_
  rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
  exact add_le_add_pam hab (natCast_le_iff.mpr hmn)

theorem lt_add_pos_pam (x : PAM M) {n : ℕ} (hn : 0 < n) : x < x + (n : PAM M) := by
  simpa only [Nat.cast_zero, add_zero] using add_lt_add_nat_pam (le_refl x) hn

private theorem freshVarA_foSingMA_lt (w x : PAM M) : max w x + 1 < freshVarA (foSingMA w x) := by
  simp only [foSingMA, freshVarA_all]
  exact lt_of_lt_of_le (lt_succ_self_pam (max w x + 1)) (le_max_left _ _)

private theorem freshVarA_foPairMA_lt (p x y : PAM M) :
    max p (max x y) + 1 < freshVarA (foPairMA p x y) := by
  simp only [foPairMA, freshVarA_all]
  exact lt_of_lt_of_le (lt_succ_self_pam _) (le_max_left _ _)

private theorem freshVarA_foKPairMA_bounds (p x y : PAM M) :
    max p (max x y) + 2 < freshVarA (foKPairMA p x y) := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hb : b = max p (max x y) + 2 := by simp [b, a, add_assoc, one_add_one_eq_two]
  rw [← hb]
  simp only [foKPairMA, freshVarA_ex]
  exact lt_of_lt_of_le (lt_succ_self_pam b) (le_trans (le_max_left (b + 1) _) (le_max_right _ _))

private theorem foKPairMA_any_iff (Ax : PAM M → Prop) (a b p x y : PAM M)
    (hap : a ≠ p) (hax : a ≠ x) (hay : a ≠ y)
    (hbp : b ≠ p) (hbx : b ≠ x) (hby : b ≠ y) (hab : a ≠ b) :
    NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))))
      (foKPairMA p x y)) := by
  let a' := max p (max x y) + 1
  let b' := a' + 1
  have ha'b' : a' ≠ b' := ne_of_lt (lt_succ_self_pam a')
  have ha'p : a' ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have ha'x : a' ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have ha'y : a' ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hb'p : b' ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hb'x : b' ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hb'y : b' ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  let zbig := max (max a b) (max p (max x y)) + 10
  have hzbig_a : zbig ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_b : zbig ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_p : zbig ≠ p :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_x : zbig ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_add_pos_pam _ (by decide)))
  have hzbig_y : zbig ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_add_pos_pam _ (by decide)))
  have ha'lt : a' < zbig := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      add_lt_add_nat_pam (le_max_right (max a b) (max p (max x y))) (by decide : 1 < 10)
  have hb'lt : b' < zbig := by
    have hlt : max p (max x y) + 2 < zbig := by
      simpa only [Nat.cast_ofNat] using
        add_lt_add_nat_pam (le_max_right (max a b) (max p (max x y))) (by decide : 2 < 10)
    simpa only [b', a', add_assoc, one_add_one_eq_two] using hlt
  have hzbig_a' : zbig ≠ a' := ne_of_gt ha'lt
  have hzbig_b' : zbig ≠ b' := ne_of_gt hb'lt
  let sing_v : PAM M → PAM M := fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fEqA zbig x))
  let pair1_v : PAM M → PAM M :=
    fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fOrA (fEqA zbig x) (fEqA zbig y)))
  let pair2_v : PAM M → PAM M → PAM M :=
    fun t₁ t₂ ↦ fAllA zbig (fIffA (fMemA zbig p) (fOrA (fEqA zbig t₁) (fEqA zbig t₂)))
  have hL : NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))))
      (fExA a (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))))) :=
    ndProvA_exCongr (ctxFreshA_zero a) (ndProvA_exCongr (ctxFreshA_zero b)
      (ndProvA_andCongr (ndProvA_iffSym (foSingMA_any_iff Ax zbig a x hzbig_a hzbig_x))
        (ndProvA_andCongr (ndProvA_iffSym (foPairMA_any_iff Ax zbig b x y hzbig_b hzbig_x hzbig_y))
          (ndProvA_iffSym (foPairMA_any_iff Ax zbig p a b hzbig_p hzbig_a hzbig_b)))))
  have hR : NDProvA Ax 0 (fIffA
      (fExA a' (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))))
      (foKPairMA p x y)) :=
    ndProvA_exCongr (ctxFreshA_zero a') (ndProvA_exCongr (ctxFreshA_zero b')
      (ndProvA_andCongr (foSingMA_any_iff Ax zbig a' x hzbig_a' hzbig_x)
        (ndProvA_andCongr (foPairMA_any_iff Ax zbig b' x y hzbig_b' hzbig_x hzbig_y)
          (foPairMA_any_iff Ax zbig p a' b' hzbig_p hzbig_a' hzbig_b'))))
  have hbA : ∀ (t₁ t₂ : PAM M), t₁ ≠ zbig → t₂ ≠ zbig →
      hasBoundA t₁ (fAndA (sing_v t₁) (fAndA (pair1_v t₂) (pair2_v t₁ t₂))) = 0 :=
        fun t₁ t₂ h1 _ ↦ by
    simp [sing_v, pair1_v, pair2_v, hasBoundA_and, hasBoundA_all, hasBoundA_iff, hasBoundA_or, h1]
  have hbB : ∀ (t₁ t₂ : PAM M), t₁ ≠ zbig → t₂ ≠ zbig →
      hasBoundA t₂ (fAndA (sing_v t₁) (fAndA (pair1_v t₂) (pair2_v t₁ t₂))) = 0 :=
        fun t₁ t₂ _ h2 ↦ by
    simp [sing_v, pair1_v, pair2_v, hasBoundA_and, hasBoundA_all, hasBoundA_iff, hasBoundA_or, h2]
  have hM : NDProvA Ax 0 (fIffA
      (fExA a (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))))
      (fExA a' (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))))) := by
    refine ndProvA_ex_alpha_iff ?_ ?_ fun ya hya1 hya2 ↦ ?_
    · simp [hasBoundA_ex, hbA a b hzbig_a.symm hzbig_b.symm, hab]
    · simp [hasBoundA_ex, hbA a' b' hzbig_a'.symm hzbig_b'.symm, ha'b']
    · have hya_gt : zbig < ya := by
        have hlt : zbig < freshVarA (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))) :=
          by
          simp only [sing_v, freshVarA_ex, freshVarA_and, freshVarA_all]
          exact lt_of_lt_of_le (lt_succ_self_pam zbig)
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        exact lt_trans hlt hya1
      have hya_b : b ≠ ya :=
        ne_of_lt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
        (lt_add_pos_pam _ (by decide))) hya_gt)
      have hya_b' : b' ≠ ya := ne_of_lt (lt_trans hb'lt hya_gt)
      have hya_z : zbig ≠ ya := ne_of_lt hya_gt
      have hsL : substA a ya (fExA b (fAndA (sing_v a) (fAndA (pair1_v b) (pair2_v a b)))) =
          fExA b (fAndA (sing_v ya) (fAndA (pair1_v b) (pair2_v ya b))) := by
        simp only [sing_v, pair1_v, pair2_v, substA_ex_ite, substA_and, substA_all, substA_iff,
          substA_or, substA_mem, substA_eq,
          ite_eq_right hab.symm, ite_eq_right hzbig_a, ↓reduceIte, ite_eq_right hax.symm,
          ite_eq_right hay.symm, ite_eq_right hap.symm]
      have hsR : substA a' ya (fExA b' (fAndA (sing_v a') (fAndA (pair1_v b') (pair2_v a' b')))) =
          fExA b' (fAndA (sing_v ya) (fAndA (pair1_v b') (pair2_v ya b'))) := by
        simp only [sing_v, pair1_v, pair2_v, substA_ex_ite, substA_and, substA_all, substA_iff,
          substA_or, substA_mem, substA_eq,
          ite_eq_right ha'b'.symm, ite_eq_right hzbig_a', ↓reduceIte,
          ite_eq_right ha'x.symm, ite_eq_right ha'y.symm, ite_eq_right ha'p.symm]
      rw [hsL, hsR]
      refine ndProvA_ex_alpha_iff (hbB ya b hya_z.symm hzbig_b.symm)
        (hbB ya b' hya_z.symm hzbig_b'.symm) fun yb _ _ ↦ ?_
      have hsub1 : substA b yb (fAndA (sing_v ya) (fAndA (pair1_v b) (pair2_v ya b))) =
          fAndA (sing_v ya) (fAndA (pair1_v yb) (pair2_v ya yb)) := by
        simp only [sing_v, pair1_v, pair2_v, substA_and, substA_all, substA_iff, substA_or,
          substA_mem, substA_eq, ite_eq_right hzbig_b, ↓reduceIte, ite_eq_right hya_b.symm,
          ite_eq_right hbx.symm, ite_eq_right hby.symm, ite_eq_right hbp.symm]
      have hsub2 : substA b' yb (fAndA (sing_v ya) (fAndA (pair1_v b') (pair2_v ya b'))) =
          fAndA (sing_v ya) (fAndA (pair1_v yb) (pair2_v ya yb)) := by
        simp only [sing_v, pair1_v, pair2_v, substA_and, substA_all, substA_iff, substA_or,
          substA_mem, substA_eq, ite_eq_right hzbig_b', ↓reduceIte, ite_eq_right hya_b'.symm,
          ite_eq_right hb'x.symm, ite_eq_right hb'y.symm, ite_eq_right hb'p.symm]
      rw [hsub1, hsub2]
      exact ndProvA_iffRefl Ax 0 _
  exact ndProvA_iffTrans hL (ndProvA_iffTrans hM hR)

theorem ndProvA_foKPairMA_rename (Ax : PAM M → Prop) (r p x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foKPairMA p x y)) (foKPairMA (rEval r p) (rEval r x)
      (rEval r y))) := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hap : a ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hax : a ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hay : a ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbp : b ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hbx : b ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hby : b ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hab : a ≠ b := ne_of_lt (lt_succ_self_pam a)
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foKPairMA p x y))
      (fExA (rEval r a) (fExA (rEval r b) (fAndA (foSingMA (rEval r a) (rEval r x))
        (fAndA (foPairMA (rEval r b) (rEval r x) (rEval r y)) (foPairMA (rEval r p) (rEval r a)
          (rEval r b))))))) := by
    simp only [foKPairMA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foSingMA_rename Ax r a x)
        (ndProvA_andCongr (ndProvA_foPairMA_rename Ax r b x y)
          (ndProvA_foPairMA_rename Ax r p a b))))
  exact ndProvA_iffTrans h1 (foKPairMA_any_iff Ax (rEval r a) (rEval r b) (rEval r p) (rEval r x)
    (rEval r y)
    ((rEval_inj r).ne hap) ((rEval_inj r).ne hax) ((rEval_inj r).ne hay)
    ((rEval_inj r).ne hbp) ((rEval_inj r).ne hbx) ((rEval_inj r).ne hby) ((rEval_inj r).ne hab))

theorem substA_noop_of_hasFreeA_zero {x y φ : PAM M} (hf : hasFreeA x φ = 0) :
    substA x y φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, hasFreeA x₀ φ₀ = 0 →
      substA x₀ y₀ φ₀ = φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (xs 1) (xs 0) = 0 → substA (xs 1) (xs 2) (xs 0) = xs 0) :=
      paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfc ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfc
    rw [h, substA_eq, ite_eq_right hfc.1.symm, ite_eq_right hfc.2.symm]
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfc
    rw [h, substA_mem, ite_eq_right hfc.1.symm, ite_eq_right hfc.2.symm]
  · rw [h, hasFreeA_pred] at hfc
    rw [h, substA_pred, fListSubstA_noop hfc]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfc
    rw [h, substA_imp, ih _ hlt₁ x₀ y₀ hfc.1, ih _ hlt₂ x₀ y₀ hfc.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, bEqA_ne_zero_iff_pam] at hfc
    rw [h, substA_all]
    by_cases hax : fArg1A c = x₀
    · rw [ite_eq_left hax]
    · rw [ite_eq_right hax]
      rcases hfc with hbad | hsub
      · exact absurd hbad.symm hax
      · rw [ih _ hlt₂ x₀ y₀ hsub]

private theorem ndProvA_substA_foKPairMA (Ax : PAM M → Prop) (u v p x y : PAM M)
    (hv : freshVarA (foKPairMA p x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foKPairMA p x y))
      (foKPairMA (if p = u then v else p) (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = p ∨ u = x ∨ u = y
  · have hle : u ≤ max p (max x y) := by
      rcases hu with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    let a := max p (max x y) + 1
    let b := a + 1
    have hua : a ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hub : b ≠ u :=
      ne_of_gt (lt_trans (lt_of_le_of_lt hle (lt_succ_self_pam _)) (lt_succ_self_pam _))
    have hvp : max a x + 1 < v := by
      have ha_eq : max a x = a :=
        max_eq_left (le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_succ_self_pam _)))
      have hb_eq : a + 1 = max p (max x y) + 2 := by simp [a, add_assoc, one_add_one_eq_two]
      rw [ha_eq, hb_eq]; exact lt_trans (freshVarA_foKPairMA_bounds p x y) hv
    have hvq1 : max b (max x y) + 1 < v := by
      have hle_b : max x y ≤ b :=
        le_of_lt (lt_trans (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
        (lt_succ_self_pam _))
      rw [max_eq_left hle_b]
      have hlt : b + 1 < freshVarA (foKPairMA p x y) := by
        simp only [foKPairMA, freshVarA_ex, freshVarA_and]
        exact lt_of_lt_of_le (by simpa [max_eq_left hle_b] using freshVarA_foPairMA_lt b x y)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact lt_trans hlt hv
    have hvq2 : max p (max a b) + 1 < v := by
      have hle_ab : max a b = b := max_eq_right (le_of_lt (lt_succ_self_pam a))
      have hle_pb : p ≤ b :=
        le_of_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
        (lt_succ_self_pam _))
      rw [hle_ab, max_eq_right hle_pb]
      have hlt : b + 1 < freshVarA (foKPairMA p x y) := by
        simp only [foKPairMA, freshVarA_ex, freshVarA_and]
        exact lt_of_lt_of_le (by simpa [hle_ab, hle_pb] using freshVarA_foPairMA_lt p a b)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact lt_trans hlt hv
    have hb_eq' : b = max p (max x y) + 2 := by simp [b, a, add_assoc, one_add_one_eq_two]
    have hva : a ≠ v := ne_of_lt (lt_trans (lt_of_lt_of_le (lt_succ_self_pam a)
      (by rw [show a + 1 = b from rfl, hb_eq'])) (lt_trans (freshVarA_foKPairMA_bounds p x y) hv))
    have hvb : b ≠ v :=
      ne_of_lt (by rw [hb_eq']; exact lt_trans (freshVarA_foKPairMA_bounds p x y) hv)
    have h_step : NDProvA Ax 0 (fIffA (substA u v (foKPairMA p x y))
        (fExA a (fExA b (fAndA (foSingMA a (if x = u then v else x))
          (fAndA (foPairMA b (if x = u then v else x) (if y = u then v else y))
                 (foPairMA (if p = u then v else p) a b)))))) := by
      have hs1 :
        NDProvA Ax 0 (fIffA (substA u v (foSingMA a x)) (foSingMA a (if x = u then v else x))) := by
        simpa only [ite_eq_right hua] using ndProvA_substA_foSingMA Ax u v a x hvp
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foPairMA b x y))
          (foPairMA b (if x = u then v else x) (if y = u then v else y))) := by
        simpa only [ite_eq_right hub] using ndProvA_substA_foPairMA Ax u v b x y hvq1
      have hs3 : NDProvA Ax 0 (fIffA (substA u v (foPairMA p a b))
          (foPairMA (if p = u then v else p) a b)) := by
        simpa only [ite_eq_right hua,
          ite_eq_right hub] using ndProvA_substA_foPairMA Ax u v p a b hvq2
      rw [show foKPairMA p x y =
        fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))) from rfl]
      rw [substA_ex_ite, ite_eq_right hua, substA_ex_ite, ite_eq_right hub, substA_and, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero a) (ndProvA_exCongr (ctxFreshA_zero b)
        (ndProvA_andCongr hs1 (ndProvA_andCongr hs2 hs3)))
    have hap' : a ≠ (if p = u then v else p) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _))]
    have hax' : a ≠ (if x = u then v else x) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    have hay' : a ≠ (if y = u then v else y) := by
      split_ifs <;> [exact hva; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    have hbp' : b ≠ (if p = u then v else p) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    have hbx' : b ≠ (if x = u then v else x) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    have hby' : b ≠ (if y = u then v else y) := by
      split_ifs <;> [exact hvb; exact ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans
        (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (lt_succ_self_pam _))]
    exact ndProvA_iffTrans h_step (foKPairMA_any_iff Ax a b (if p = u then v else p)
      (if x = u then v else x) (if y =
        u then v else y) hap' hax' hay' hbp' hbx' hby' (ne_of_lt (lt_succ_self_pam a)))
  · push Not at hu
    have hf : hasFreeA u (foKPairMA p x y) = 0 := by
      simp [hasFreeA_foKPairMA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2.1, hu.2.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.1.symm,
      ite_eq_right hu.2.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem foMemSA_any_iff (Ax : PAM M → Prop) (w x y : PAM M)
    (hwx : w ≠ x) (hwy : w ≠ y) :
    NDProvA Ax 0 (fIffA (fExA w (fAndA (foSingMA w x) (fMemA w y))) (foMemSA x y)) := by
  let w' := max x y + 1
  have hw'x : w' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hw'y : w' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  let zbig := max w (max x y) + 10
  have hzbig_w : zbig ≠ w :=
    ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_add_pos_pam _ (by decide)))
  have hzbig_x : zbig ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_y : zbig ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_pos_pam _
    (by decide)))
  have hzbig_w' : zbig ≠ w' := ne_of_gt (by
    simpa only [Nat.cast_one,
      Nat.cast_ofNat] using add_lt_add_nat_pam (le_max_right w (max x y)) (by decide : 1 < 10))
  let s1 : PAM M → PAM M := fun t ↦ fAllA zbig (fIffA (fMemA zbig t) (fEqA zbig x))
  have hL : NDProvA Ax 0 (fIffA (fExA w (fAndA (foSingMA w x) (fMemA w y)))
      (fExA w (fAndA (s1 w) (fMemA w y)))) :=
    ndProvA_exCongr (ctxFreshA_zero w)
      (ndProvA_andCongr (ndProvA_iffSym (foSingMA_any_iff Ax zbig w x hzbig_w hzbig_x))
        (ndProvA_iffRefl Ax 0 _))
  have hR : NDProvA Ax 0 (fIffA (fExA w' (fAndA (s1 w') (fMemA w' y))) (foMemSA x y)) :=
    ndProvA_exCongr (ctxFreshA_zero w')
      (ndProvA_andCongr (foSingMA_any_iff Ax zbig w' x hzbig_w' hzbig_x) (ndProvA_iffRefl Ax 0 _))
  have hb : ∀ t, t ≠ zbig → hasBoundA t (fAndA (s1 t) (fMemA t y)) = 0 := fun t ht ↦ by
    simp [s1, hasBoundA_and, hasBoundA_all, hasBoundA_iff, ht]
  have hM : NDProvA Ax 0 (fIffA (fExA w (fAndA (s1 w) (fMemA w y)))
      (fExA w' (fAndA (s1 w') (fMemA w' y)))) := by
    refine ndProvA_ex_alpha_iff (hb w hzbig_w.symm) (hb w' hzbig_w'.symm) fun u _ _ ↦ ?_
    simp only [s1, substA_and, substA_all, substA_iff, substA_mem, substA_eq,
      ite_eq_right hzbig_w, ite_eq_right hzbig_w', ↓reduceIte, ite_eq_right hwx.symm,
        ite_eq_right hwy.symm,
      ite_eq_right hw'x.symm, ite_eq_right hw'y.symm]
    exact ndProvA_iffRefl Ax 0 _
  exact ndProvA_iffTrans hL (ndProvA_iffTrans hM hR)

theorem ndProvA_foMemSA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foMemSA x y)) (foMemSA (rEval r x) (rEval r y))) := by
  let w := max x y + 1
  have hwx : w ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hwy : w ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foMemSA x y))
      (fExA (rEval r w) (fAndA (foSingMA (rEval r w) (rEval r x)) (fMemA (rEval r w)
        (rEval r y))))) := by
    simp only [foMemSA, renameA_ex, renameA_and, renameA_mem]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foSingMA_rename Ax r w x) (ndProvA_iffRefl Ax 0 _))
  exact ndProvA_iffTrans h1 (foMemSA_any_iff Ax (rEval r w) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hwx) ((rEval_inj r).ne hwy))

theorem ndProvA_substA_foMemSA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foMemSA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foMemSA x y))
      (foMemSA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let w := max x y + 1
    have huw : w ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hxw : x < w := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hlt_w : max w x + 1 < freshVarA (foMemSA x y) := by
      rw [max_eq_left (le_of_lt hxw)]
      simp only [foMemSA, freshVarA_ex, freshVarA_and]
      exact lt_of_lt_of_le (by simpa [max_eq_left (le_of_lt hxw)] using freshVarA_foSingMA_lt w x)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hvw : w ≠ v := ne_of_lt (lt_trans (lt_of_lt_of_le (lt_succ_self_pam w) (by
      rw [max_eq_left (le_of_lt hxw)])) (lt_trans hlt_w hv))
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foMemSA x y))
        (fExA w (fAndA (foSingMA w (if x = u then v else x)) (fMemA w (if y =
          u then v else y))))) := by
      rw [show foMemSA x y = fExA w (fAndA (foSingMA w x) (fMemA w y)) from rfl]
      simp only [substA_ex_ite, substA_and, substA_mem, ite_eq_right huw]
      exact ndProvA_exCongr (ctxFreshA_zero w)
        (ndProvA_andCongr (by simpa only [ite_eq_right huw] using
          ndProvA_substA_foSingMA Ax u v w x (lt_trans hlt_w hv)) (ndProvA_iffRefl Ax 0 _))
    refine ndProvA_iffTrans hstep (foMemSA_any_iff Ax w _ _ ?_ ?_)
    · split_ifs <;> [exact hvw; exact ne_of_gt hxw]
    · split_ifs <;> [exact hvw; exact ne_of_gt (lt_of_le_of_lt (le_max_right _ _)
        (lt_succ_self_pam _))]
  · push Not at hu
    have hf : hasFreeA u (foMemSA x y) = 0 := by
      simp [hasFreeA_foMemSA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem hasBoundA_foKPairMA_of_lt {v p x y : PAM M} (hv : v ≤ max p (max x y)) :
    hasBoundA v (foKPairMA p x y) = 0 := by
  let a := max p (max x y) + 1
  let b := a + 1
  have hva : v < a := lt_of_le_of_lt hv (lt_succ_self_pam _)
  have hvb : v < b := lt_trans hva (lt_succ_self_pam _)
  have h1 : v ≤ max a x := le_trans (le_of_lt hva) (le_max_left _ _)
  have h2 : v ≤ max b (max x y) := le_trans (le_of_lt hvb) (le_max_left _ _)
  have h3 : v ≤ max p (max a b) := le_trans hv (max_le_max (le_refl p)
    (le_trans (le_of_lt (lt_of_le_of_lt (le_max_right p (max x y)) (lt_succ_self_pam _)))
      (le_max_left a b)))
  rw [show foKPairMA p x y =
    fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b)))) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hva, ne_of_lt hvb,
    hasBoundA_foSingMA_of_lt h1, hasBoundA_foPairMA_of_lt h2, hasBoundA_foPairMA_of_lt h3]

theorem hasBoundA_foMemSA_of_lt {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foMemSA x y) = 0 := by
  let w := max x y + 1
  have hvw : v < w := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foMemSA x y = fExA w (fAndA (foSingMA w x) (fMemA w y)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvw,
    hasBoundA_foSingMA_of_lt (le_trans (le_of_lt hvw) (le_max_left _ _))]

private theorem foPairInA_any_iff (Ax : PAM M → Prop) (q r a b : PAM M)
    (hqr : q ≠ r) (hqa : q ≠ a) (hqb : q ≠ b) :
    NDProvA Ax 0 (fIffA (fExA q (fAndA (foKPairMA q a b) (foMemSA q r))) (foPairInA r a b)) := by
  let q' := max r (max a b) + 1
  have hq'r : q' ≠ r := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hq'a : q' ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hq'b : q' ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbL : hasBoundA q (fAndA (foKPairMA q a b) (foMemSA q r)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foKPairMA_of_lt (le_max_left q (max a b)),
      hasBoundA_foMemSA_of_lt (le_max_left q r)]
  have hbR : hasBoundA q' (fAndA (foKPairMA q' a b) (foMemSA q' r)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foKPairMA_of_lt (le_max_left q' (max a b)),
      hasBoundA_foMemSA_of_lt (le_max_left q' r)]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foKPairMA Ax q y q a b (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foMemSA Ax q y q r (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foKPairMA Ax q' y q' a b (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foMemSA Ax q' y q' r (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hqa.symm, ite_eq_right hqb.symm,
    ite_eq_right hqr.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hq'a.symm, ite_eq_right hq'b.symm,
    ite_eq_right hq'r.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foPairInA_rename (Ax : PAM M → Prop) (r r₀ a b : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foPairInA r₀ a b))
      (foPairInA (rEval r r₀) (rEval r a) (rEval r b))) := by
  let q := max r₀ (max a b) + 1
  have hqr : q ≠ r₀ := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hqa : q ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hqb : q ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foPairInA r₀ a b))
      (fExA (rEval r q) (fAndA (foKPairMA (rEval r q) (rEval r a) (rEval r b)) (foMemSA (rEval r q)
        (rEval r r₀))))) := by
    simp only [foPairInA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foKPairMA_rename Ax r q a b) (ndProvA_foMemSA_rename Ax r q r₀))
  exact ndProvA_iffTrans h1 (foPairInA_any_iff Ax (rEval r q) (rEval r r₀) (rEval r a) (rEval r b)
    ((rEval_inj r).ne hqr) ((rEval_inj r).ne hqa) ((rEval_inj r).ne hqb))

private theorem hasBoundA_foPairInA_of_lt {v r a b : PAM M} (hv : v ≤ max r (max a b)) :
    hasBoundA v (foPairInA r a b) = 0 := by
  let q := max r (max a b) + 1
  have hvq : v < q := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvq,
    hasBoundA_foKPairMA_of_lt (le_trans (le_of_lt hvq) (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hvq) (le_max_left _ _))]

private theorem ndProvA_substA_foPairInA (Ax : PAM M → Prop) (u v r a b : PAM M)
    (hv : freshVarA (foPairInA r a b) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foPairInA r a b))
      (foPairInA (if r = u then v else r) (if a = u then v else a) (if b = u then v else b))) := by
  by_cases hu : u = r ∨ u = a ∨ u = b
  · have hle : u ≤ max r (max a b) := by
      rcases hu with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    let q := max r (max a b) + 1
    have huq : q ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hfk : freshVarA (foKPairMA q a b) ≤ freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfm : freshVarA (foMemSA q r) ≤ freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hq_lt : q < freshVarA (foPairInA r a b) := by
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl,
        freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam q) (le_max_left _ _)
    have hvq : q ≠ v := ne_of_lt (lt_trans hq_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foPairInA r a b))
        (fExA q (fAndA (foKPairMA q (if a = u then v else a) (if b = u then v else b))
                       (foMemSA q (if r = u then v else r))))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foKPairMA q a b))
          (foKPairMA q (if a = u then v else a) (if b = u then v else b))) := by
        simpa only [ite_eq_right huq] using ndProvA_substA_foKPairMA Ax u v q a b
          (lt_of_le_of_lt hfk hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foMemSA q r))
          (foMemSA q (if r = u then v else r))) := by
        simpa only [ite_eq_right huq] using ndProvA_substA_foMemSA Ax u v q r
          (lt_of_le_of_lt hfm hv)
      rw [show foPairInA r a b = fExA q (fAndA (foKPairMA q a b) (foMemSA q r)) from rfl]
      rw [substA_ex_ite, ite_eq_right huq, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero q) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foPairInA_any_iff Ax q _ _ _ ?_ ?_ ?_)
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _)
        (lt_succ_self_pam _))]
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
    · split_ifs <;> [exact hvq; exact ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_max_right _ _)) (lt_succ_self_pam _))]
  · push Not at hu
    have hf : hasFreeA u (foPairInA r a b) = 0 := by
      simp [hasFreeA_foPairInA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2.1, hu.2.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.1.symm,
      ite_eq_right hu.2.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem inner_ex_alpha (Ax : PAM M → Prop) (r u b v v' : PAM M)
    (hvr : v ≠ r) (hvu : v ≠ u) (hvb : v ≠ b)
    (hv'r : v' ≠ r) (hv'u : v' ≠ u) (hv'b : v' ≠ b) :
    NDProvA Ax 0 (fIffA (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))
                        (fExA v' (fAndA (foMemSA v' b) (foPairInA r u v')))) := by
  have hbL : hasBoundA v (fAndA (foMemSA v b) (foPairInA r u v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left v b),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right u v) (le_max_right r (max u v)))]
  have hbR : hasBoundA v' (fAndA (foMemSA v' b) (foPairInA r u v')) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left v' b),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right u v') (le_max_right r (max u v')))]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax v y v b (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foPairInA Ax v y r u v (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foMemSA Ax v' y v' b (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foPairInA Ax v' y r u v' (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hvb.symm, ite_eq_right hvr.symm,
    ite_eq_right hvu.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hv'b.symm, ite_eq_right hv'r.symm,
    ite_eq_right hv'u.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

private theorem inner_ex_sym_alpha (Ax : PAM M → Prop) (r a v u u' : PAM M)
    (hur : u ≠ r) (hua : u ≠ a) (huv : u ≠ v)
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) (hu'v : u' ≠ v) :
    NDProvA Ax 0 (fIffA (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))
                        (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v)))) := by
  have hbL : hasBoundA u (fAndA (foMemSA u a) (foPairInA r u v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u a),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u v) (le_max_right r (max u v)))]
  have hbR : hasBoundA u' (fAndA (foMemSA u' a) (foPairInA r u' v)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u' a),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u' v) (le_max_right r (max u' v)))]
  refine ndProvA_ex_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
  rw [freshVarA_and] at hy1 hy2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax u y u a (lt_of_le_of_lt (le_max_left _ _) hy1)
  have h2 := ndProvA_substA_foPairInA Ax u y r u v (lt_of_le_of_lt (le_max_right _ _) hy1)
  have h3 := ndProvA_substA_foMemSA Ax u' y u' a (lt_of_le_of_lt (le_max_left _ _) hy2)
  have h4 := ndProvA_substA_foPairInA Ax u' y r u' v (lt_of_le_of_lt (le_max_right _ _) hy2)
  simp only [↓reduceIte, ite_eq_right hua.symm, ite_eq_right hur.symm,
    ite_eq_right huv.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hu'a.symm, ite_eq_right hu'r.symm,
    ite_eq_right hu'v.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

private theorem left_all_alpha (Ax : PAM M → Prop) (r a b u v u' v' : PAM M)
    (hur : u ≠ r) (hua : u ≠ a) (hub : u ≠ b) (huv : u ≠ v)
    (hvr : v ≠ r) (hvb : v ≠ b)
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) (hu'b : u' ≠ b) (hu'v' : u' ≠ v')
    (hv'r : v' ≠ r) (hv'b : v' ≠ b) :
    NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA v' (fAndA (foMemSA v' b) (foPairInA r u' v')))))) := by
  let vz := max (max r (max a b)) (max (max u u') (max v v')) + 1
  have hvzr : vz ≠ r :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have hvza : vz ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have hvzb : vz ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have hvzu : vz ≠ u :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzu' : vz ≠ u' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzv : vz ≠ v :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hvzv' : vz ≠ v' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hu_lt_vz : u < vz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have hu'_lt_vz : u' < vz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have h1 : NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))))) :=
    ndProvA_allCongr (ctxFreshA_zero u) (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_alpha Ax r u b v vz hvr huv.symm hvb hvzr hvzu hvzb))
  have h2 : NDProvA Ax 0 (fIffA
      (fAllA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA v' (fAndA (foMemSA v' b) (foPairInA r u' v')))))) :=
    ndProvA_allCongr (ctxFreshA_zero u') (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_alpha Ax r u' b vz v' hvzr hvzu' hvzb hv'r hu'v'.symm hv'b))
  have hbL : hasBoundA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))) =
    0 := by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, hvzu.symm,
      hasBoundA_foMemSA_of_lt (le_max_left u a),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hu_lt_vz) (le_max_left vz b)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u vz) (le_max_right r (max u vz)))]
  have hbR :
    hasBoundA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))) = 0 :=
    by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, hvzu'.symm,
      hasBoundA_foMemSA_of_lt (le_max_left u' a),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hu'_lt_vz) (le_max_left vz b)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_left u' vz) (le_max_right r (max u' vz)))]
  have hm : NDProvA Ax 0 (fIffA
      (fAllA u (fImpA (foMemSA u a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u vz)))))
      (fAllA u' (fImpA (foMemSA u' a) (fExA vz (fAndA (foMemSA vz b) (foPairInA r u' vz)))))) := by
    refine ndProvA_all_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
    rw [freshVarA_imp, freshVarA_ex, freshVarA_and] at hy1 hy2
    rw [substA_imp, substA_imp, substA_ex_ite, substA_ex_ite, ite_eq_right hvzu, ite_eq_right hvzu',
      substA_and, substA_and]
    have hy1_mem : freshVarA (foMemSA u a) < y := lt_of_le_of_lt (le_max_left _ _) hy1
    have hy1_mem2 : freshVarA (foMemSA vz b) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy1_pin : freshVarA (foPairInA r u vz) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy2_mem : freshVarA (foMemSA u' a) < y := lt_of_le_of_lt (le_max_left _ _) hy2
    have hy2_mem2 : freshVarA (foMemSA vz b) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have hy2_pin : freshVarA (foPairInA r u' vz) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have a1 := ndProvA_substA_foMemSA Ax u y u a hy1_mem
    have a2 := ndProvA_substA_foMemSA Ax u y vz b hy1_mem2
    have a3 := ndProvA_substA_foPairInA Ax u y r u vz hy1_pin
    have b1 := ndProvA_substA_foMemSA Ax u' y u' a hy2_mem
    have b2 := ndProvA_substA_foMemSA Ax u' y vz b hy2_mem2
    have b3 := ndProvA_substA_foPairInA Ax u' y r u' vz hy2_pin
    simp only [↓reduceIte, ite_eq_right hua.symm, ite_eq_right hub.symm,
      ite_eq_right hvzu, ite_eq_right hur.symm] at a1 a2 a3
    simp only [↓reduceIte, ite_eq_right hu'a.symm, ite_eq_right hu'b.symm,
      ite_eq_right hvzu', ite_eq_right hu'r.symm] at b1 b2 b3
    exact ndProvA_impCongr (ndProvA_iffTrans a1 (ndProvA_iffSym b1))
      (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans a2
        (ndProvA_iffSym b2))
        (ndProvA_iffTrans a3 (ndProvA_iffSym b3))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hm h2)

private theorem right_all_alpha (Ax : PAM M → Prop) (r a b u v u' v' : PAM M)
    (hvr : v ≠ r) (hva : v ≠ a) (hvb : v ≠ b) (huv : u ≠ v)
    (hur : u ≠ r) (hua : u ≠ a)
    (hv'r : v' ≠ r) (hv'a : v' ≠ a) (hv'b : v' ≠ b) (hu'v' : u' ≠ v')
    (hu'r : u' ≠ r) (hu'a : u' ≠ a) :
    NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v')))))) := by
  let uz := max (max r (max a b)) (max (max u u') (max v v')) + 1
  have huzr : uz ≠ r :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have huza : uz ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have huzb : uz ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (lt_succ_self_pam _))
  have huzu : uz ≠ u :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzu' : uz ≠ u' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzv : uz ≠ v :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have huzv' : uz ≠ v' :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (lt_succ_self_pam _))
  have hv_lt_uz : v < uz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have hv'_lt_uz : v' < uz :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    (lt_succ_self_pam _)
  have h1 : NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v)))))
      (fAllA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))))) :=
    ndProvA_allCongr (ctxFreshA_zero v) (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_sym_alpha Ax r a v u uz hur hua huv huzr huza huzv))
  have h2 : NDProvA Ax 0 (fIffA
      (fAllA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA u' (fAndA (foMemSA u' a) (foPairInA r u' v')))))) :=
    ndProvA_allCongr (ctxFreshA_zero v') (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (inner_ex_sym_alpha Ax r a v' uz u' huzr huza huzv' hu'r hu'a hu'v'))
  have hbL : hasBoundA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))) =
    0 := by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, huzv.symm,
      hasBoundA_foMemSA_of_lt (le_max_left v b),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hv_lt_uz) (le_max_left uz a)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right uz v) (le_max_right r (max uz v)))]
  have hbR :
    hasBoundA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))) = 0 :=
    by
    simp [hasBoundA_imp, hasBoundA_ex, hasBoundA_and, huzv'.symm,
      hasBoundA_foMemSA_of_lt (le_max_left v' b),
      hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hv'_lt_uz) (le_max_left uz a)),
      hasBoundA_foPairInA_of_lt (le_trans (le_max_right uz v') (le_max_right r (max uz v')))]
  have hm : NDProvA Ax 0 (fIffA
      (fAllA v (fImpA (foMemSA v b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v)))))
      (fAllA v' (fImpA (foMemSA v' b) (fExA uz (fAndA (foMemSA uz a) (foPairInA r uz v')))))) := by
    refine ndProvA_all_alpha_iff hbL hbR fun y hy1 hy2 ↦ ?_
    rw [freshVarA_imp, freshVarA_ex, freshVarA_and] at hy1 hy2
    rw [substA_imp, substA_imp, substA_ex_ite, substA_ex_ite, ite_eq_right huzv, ite_eq_right huzv',
      substA_and, substA_and]
    have hy1_mem : freshVarA (foMemSA v b) < y := lt_of_le_of_lt (le_max_left _ _) hy1
    have hy1_mem2 : freshVarA (foMemSA uz a) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy1_pin : freshVarA (foPairInA r uz v) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy1
    have hy2_mem : freshVarA (foMemSA v' b) < y := lt_of_le_of_lt (le_max_left _ _) hy2
    have hy2_mem2 : freshVarA (foMemSA uz a) < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have hy2_pin : freshVarA (foPairInA r uz v') < y :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hy2
    have a1 := ndProvA_substA_foMemSA Ax v y v b hy1_mem
    have a2 := ndProvA_substA_foMemSA Ax v y uz a hy1_mem2
    have a3 := ndProvA_substA_foPairInA Ax v y r uz v hy1_pin
    have b1 := ndProvA_substA_foMemSA Ax v' y v' b hy2_mem
    have b2 := ndProvA_substA_foMemSA Ax v' y uz a hy2_mem2
    have b3 := ndProvA_substA_foPairInA Ax v' y r uz v' hy2_pin
    simp only [↓reduceIte, ite_eq_right hvb.symm, ite_eq_right hva.symm, ite_eq_right huzv,
      ite_eq_right hvr.symm] at a1 a2 a3
    simp only [↓reduceIte, ite_eq_right hv'b.symm, ite_eq_right hv'a.symm, ite_eq_right huzv',
      ite_eq_right hv'r.symm] at b1 b2 b3
    exact ndProvA_impCongr (ndProvA_iffTrans a1 (ndProvA_iffSym b1))
      (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans a2
        (ndProvA_iffSym b2))
        (ndProvA_iffTrans a3 (ndProvA_iffSym b3))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hm h2)

private theorem foIsBisimVA_any_iff (Ax : PAM M → Prop) (r a b u v : PAM M)
    (hra : r ≠ a) (hrb : r ≠ b) (hru : r ≠ u) (hrv : r ≠ v)
    (hab : a ≠ b) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (huv : u ≠ v) :
    NDProvA Ax 0 (fIffA (foIsBisimVA r a b u v) (foIsBisimA r)) := by
  let a' := r + 1
  let b' := r + 2
  let u' := r + 3
  let v' := r + 4
  have hra' : r ≠ a' := ne_of_lt (lt_succ_self_pam r)
  have hrb' : r ≠ b' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 2))
  have hru' : r ≠ u' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 3))
  have hrv' : r ≠ v' := ne_of_lt (lt_add_pos_pam r (by decide : 0 < 4))
  have ha'b' : a' ≠ b' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 2))
  have ha'u' : a' ≠ u' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 3))
  have ha'v' : a' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 4))
  have hb'u' : b' ≠ u' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 3))
  have hb'v' : b' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 4))
  have hu'v' : u' ≠ v' :=
    ne_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 3 < 4))
  let M0 : PAM M := max (max r (max a b)) (max (max u v) (max r v'))
  let bz := M0 + 1
  let uz := M0 + 10
  let vz := M0 + 11
  have hrM : r ≤ M0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have haM : a ≤ M0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hbM : b ≤ M0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have huM : u ≤ M0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hvM : v ≤ M0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hv'M : v' ≤ M0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have ha'M : a' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by
    decide : 1 < 4))) hv'M
  have hb'M : b' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 2 < 4))) hv'M
  have hu'M : u' ≤ M0 :=
    le_trans (le_of_lt
    (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r) (by decide : 3 < 4))) hv'M
  have hbz_uz : bz < uz := by
    simpa only [Nat.cast_one,
    Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl M0) (by decide : 1 < 10)
  have huz_vz : uz < vz := by
    simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl M0) (by decide : 10 < 11)
  have hlt_uz : ∀ {w : PAM M}, w ≤ M0 → w < uz := fun hw ↦
    lt_of_le_of_lt hw (lt_add_pos_pam M0 (by decide : 0 < 10))
  have hlt_vz : ∀ {w : PAM M}, w ≤ M0 → w < vz := fun hw ↦
    lt_trans (hlt_uz hw) huz_vz
  have hlt_bz : ∀ {w : PAM M}, w ≤ M0 → w < bz := fun hw ↦
    lt_of_le_of_lt hw (lt_succ_self_pam M0)
  have huzr : uz ≠ r := ne_of_gt (hlt_uz hrM)
  have huza : uz ≠ a := ne_of_gt (hlt_uz haM)
  have huzb : uz ≠ b := ne_of_gt (hlt_uz hbM)
  have huzu : uz ≠ u := ne_of_gt (hlt_uz huM)
  have huzv : uz ≠ v := ne_of_gt (hlt_uz hvM)
  have huza' : uz ≠ a' := ne_of_gt (hlt_uz ha'M)
  have huzb' : uz ≠ b' := ne_of_gt (hlt_uz hb'M)
  have hvzr : vz ≠ r := ne_of_gt (hlt_vz hrM)
  have hvza : vz ≠ a := ne_of_gt (hlt_vz haM)
  have hvzb : vz ≠ b := ne_of_gt (hlt_vz hbM)
  have hvzu : vz ≠ u := ne_of_gt (hlt_vz huM)
  have hvzv : vz ≠ v := ne_of_gt (hlt_vz hvM)
  have hvza' : vz ≠ a' := ne_of_gt (hlt_vz ha'M)
  have hvzb' : vz ≠ b' := ne_of_gt (hlt_vz hb'M)
  have huzvz : uz ≠ vz := ne_of_lt huz_vz
  have hbzr : bz ≠ r := ne_of_gt (hlt_bz hrM)
  have hbza : bz ≠ a := ne_of_gt (hlt_bz haM)
  have hbza' : bz ≠ a' := ne_of_gt (hlt_bz ha'M)
  have hbzuz : bz ≠ uz := ne_of_lt hbz_uz
  have hbzvz : bz ≠ vz := ne_of_lt (lt_trans hbz_uz huz_vz)
  have h1 : NDProvA Ax 0 (fIffA (foIsBisimVA r a b u v) (foIsBisimVA r a b uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_allCongr (ctxFreshA_zero b)
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_andCongr
          (left_all_alpha Ax r a b u v uz vz hru.symm hau.symm hbu.symm huv hrv.symm hbv.symm
            huzr huza huzb huzvz hvzr hvzb)
          (right_all_alpha Ax r a b u v uz vz hrv.symm hav.symm hbv.symm huv hru.symm hau.symm
            hvzr hvza hvzb huzvz huzr huza))))
  have h2 : NDProvA Ax 0 (fIffA (foIsBisimVA r a' b' uz vz) (foIsBisimVA r a' b' u' v')) :=
    ndProvA_allCongr (ctxFreshA_zero a') (ndProvA_allCongr (ctxFreshA_zero b')
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_andCongr
          (left_all_alpha Ax r a' b' uz vz u' v' huzr huza' huzb' huzvz hvzr hvzb'
            hru'.symm ha'u'.symm hb'u'.symm hu'v' hrv'.symm hb'v'.symm)
          (right_all_alpha Ax r a' b' uz vz u' v' hvzr hvza' hvzb' huzvz huzr huza'
            hrv'.symm ha'v'.symm hb'v'.symm hu'v' hru'.symm ha'u'.symm))))
  let body_b : PAM M → PAM M → PAM M := fun x y ↦
    fImpA (foPairInA r x y)
      (fAndA (fAllA uz (fImpA (foMemSA uz x) (fExA vz (fAndA (foMemSA vz y) (foPairInA r uz vz)))))
             (fAllA vz (fImpA (foMemSA vz y) (fExA uz (fAndA (foMemSA uz x) (foPairInA r uz vz))))))
  have h_b_aux : ∀ x y₁ y₂ : PAM M, x < uz → y₁ < uz → y₂ < uz →
      y₁ ≠ r → y₁ ≠ x → y₂ ≠ r → y₂ ≠ x →
      NDProvA Ax 0 (fIffA (fAllA y₁ (body_b x y₁)) (fAllA y₂ (body_b x y₂))) := by
    intro x y₁ y₂ hxuz hy1uz hy2uz hy1r hy1x hy2r hy2x
    have hx_lt_vz : x < vz := lt_trans hxuz huz_vz
    have hy1_lt_vz : y₁ < vz := lt_trans hy1uz huz_vz
    have hy2_lt_vz : y₂ < vz := lt_trans hy2uz huz_vz
    have hxuz' : x ≠ uz := ne_of_lt hxuz
    have hy1uz' : y₁ ≠ uz := ne_of_lt hy1uz
    have hy1vz' : y₁ ≠ vz := ne_of_lt hy1_lt_vz
    have hy2uz' : y₂ ≠ uz := ne_of_lt hy2uz
    have hy2vz' : y₂ ≠ vz := ne_of_lt hy2_lt_vz
    have hb1 : hasBoundA y₁ (body_b x y₁) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_imp, hasBoundA_and, hasBoundA_all, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hasBoundA_foPairInA_of_lt (le_trans (le_max_right x y₁) (le_max_right r (max x y₁))),
        ⟨hy1uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy1uz) (le_max_left uz x)),
          hy1vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₁),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy1uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hy1vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₁),
          hy1uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy1uz) (le_max_left uz x)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy1uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    have hb2 : hasBoundA y₂ (body_b x y₂) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_imp, hasBoundA_and, hasBoundA_all, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hasBoundA_foPairInA_of_lt (le_trans (le_max_right x y₂) (le_max_right r (max x y₂))),
        ⟨hy2uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy2uz) (le_max_left uz x)),
          hy2vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₂),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy2uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hy2vz', hasBoundA_foMemSA_of_lt (le_max_right vz y₂),
          hy2uz', hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hy2uz) (le_max_left uz x)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt hy2uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    refine ndProvA_all_alpha_iff hb1 hb2 fun w hw1 hw2 ↦ ?_
    dsimp only [body_b] at hw1 hw2
    simp only [freshVarA_imp, freshVarA_and, freshVarA_all, freshVarA_ex, max_lt_iff] at hw1 hw2
    rcases hw1 with ⟨hw1_p1, ⟨_, hw1_m1, _, hw1_m2, hw1_p2⟩, _⟩
    rcases hw2 with ⟨hw2_p1, ⟨_, hw2_m1, _, hw2_m2, hw2_p2⟩, _⟩
    simp only [body_b, substA_imp, substA_and, substA_all, substA_ex_ite, ite_eq_right hy1uz'.symm,
      ite_eq_right hy1vz'.symm,
      ite_eq_right hy2uz'.symm, ite_eq_right hy2vz'.symm]
    have s1 := ndProvA_substA_foPairInA Ax y₁ w r x y₁ hw1_p1
    have s2 := ndProvA_substA_foMemSA Ax y₁ w uz x hw1_m1
    have s3 := ndProvA_substA_foMemSA Ax y₁ w vz y₁ hw1_m2
    have s4 := ndProvA_substA_foPairInA Ax y₁ w r uz vz hw1_p2
    have t1 := ndProvA_substA_foPairInA Ax y₂ w r x y₂ hw2_p1
    have t2 := ndProvA_substA_foMemSA Ax y₂ w uz x hw2_m1
    have t3 := ndProvA_substA_foMemSA Ax y₂ w vz y₂ hw2_m2
    have t4 := ndProvA_substA_foPairInA Ax y₂ w r uz vz hw2_p2
    simp only [↓reduceIte, ite_eq_right hy1r.symm, ite_eq_right hy1x.symm, ite_eq_right hy1uz'.symm,
      ite_eq_right hy1vz'.symm] at s1 s2 s3 s4
    simp only [↓reduceIte, ite_eq_right hy2r.symm, ite_eq_right hy2x.symm, ite_eq_right hy2uz'.symm,
      ite_eq_right hy2vz'.symm] at t1 t2 t3 t4
    exact ndProvA_impCongr (ndProvA_iffTrans s1 (ndProvA_iffSym t1))
      (ndProvA_andCongr
        (ndProvA_allCongr (ctxFreshA_zero uz) (ndProvA_impCongr (ndProvA_iffTrans s2
          (ndProvA_iffSym t2))
          (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans s3
            (ndProvA_iffSym t3))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))
        (ndProvA_allCongr (ctxFreshA_zero vz) (ndProvA_impCongr (ndProvA_iffTrans s3
          (ndProvA_iffSym t3))
          (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans s2
            (ndProvA_iffSym t2))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4)))))))
  have hb_mid1 : NDProvA Ax 0 (fIffA (foIsBisimVA r a b uz vz) (foIsBisimVA r a bz uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (h_b_aux a b bz (hlt_uz haM)
      (hlt_uz hbM) hbz_uz hrb.symm hab.symm hbzr hbza)
  have hb_mid2 : NDProvA Ax 0 (fIffA (foIsBisimVA r a' bz uz vz) (foIsBisimVA r a' b' uz vz)) :=
    ndProvA_allCongr (ctxFreshA_zero a') (h_b_aux a' bz b' (hlt_uz ha'M) hbz_uz
      (hlt_uz hb'M) hbzr hbza' hrb'.symm ha'b'.symm)
  have ha_mid : NDProvA Ax 0 (fIffA (foIsBisimVA r a bz uz vz) (foIsBisimVA r a' bz uz vz)) := by
    have ha_lt_bz : a < bz := hlt_bz haM
    have ha'_lt_bz : a' < bz := hlt_bz ha'M
    have ha_lt_uz : a < uz := hlt_uz haM
    have ha'_lt_uz : a' < uz := hlt_uz ha'M
    have hba1 : hasBoundA a (fAllA bz (body_b a bz)) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hbza.symm,
        hasBoundA_foPairInA_of_lt (le_trans (le_max_left a bz) (le_max_right r (max a bz))),
        ⟨huza.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a),
          hvza.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha_lt_bz) (le_max_right vz bz)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hvza.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha_lt_bz) (le_max_right vz bz)),
          huza.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    have hba2 : hasBoundA a' (fAllA bz (body_b a' bz)) = 0 := by
      dsimp only [body_b]
      simp only [hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
        bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hbza'.symm,
        hasBoundA_foPairInA_of_lt (le_trans (le_max_left a' bz) (le_max_right r (max a' bz))),
        ⟨huza'.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a'),
          hvza'.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha'_lt_bz) (le_max_right vz bz)),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha'_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩,
        ⟨hvza'.symm, hasBoundA_foMemSA_of_lt (le_trans (le_of_lt ha'_lt_bz) (le_max_right vz bz)),
          huza'.symm, hasBoundA_foMemSA_of_lt (le_max_right uz a'),
          hasBoundA_foPairInA_of_lt (le_trans (le_of_lt ha'_lt_uz) (le_trans (le_max_left uz vz)
            (le_max_right r (max uz vz))))⟩⟩
    refine ndProvA_all_alpha_iff hba1 hba2 fun w hw1 hw2 ↦ ?_
    rw [freshVarA_all] at hw1 hw2
    simp only [freshVarA_imp, freshVarA_and, freshVarA_all, freshVarA_ex, max_lt_iff] at hw1 hw2
    rcases hw1 with ⟨_, hw1_p1, ⟨_, hw1_m1, _, hw1_m2, hw1_p2⟩, _⟩
    rcases hw2 with ⟨_, hw2_p1, ⟨_, hw2_m1, _, hw2_m2, hw2_p2⟩, _⟩
    simp only [substA_all, substA_imp, substA_and, substA_ex_ite,
      ite_eq_right hbza, ite_eq_right huza, ite_eq_right hvza, ite_eq_right hbza',
        ite_eq_right huza', ite_eq_right hvza']
    have s1 := ndProvA_substA_foPairInA Ax a w r a bz hw1_p1
    have s2 := ndProvA_substA_foMemSA Ax a w uz a hw1_m1
    have s3 := ndProvA_substA_foMemSA Ax a w vz bz hw1_m2
    have s4 := ndProvA_substA_foPairInA Ax a w r uz vz hw1_p2
    have t1 := ndProvA_substA_foPairInA Ax a' w r a' bz hw2_p1
    have t2 := ndProvA_substA_foMemSA Ax a' w uz a' hw2_m1
    have t3 := ndProvA_substA_foMemSA Ax a' w vz bz hw2_m2
    have t4 := ndProvA_substA_foPairInA Ax a' w r uz vz hw2_p2
    simp only [↓reduceIte, ite_eq_right hra, ite_eq_right hbza, ite_eq_right huza,
      ite_eq_right hvza] at s1 s2 s3 s4
    simp only [↓reduceIte, ite_eq_right hra', ite_eq_right hbza', ite_eq_right huza',
      ite_eq_right hvza'] at t1 t2 t3 t4
    exact ndProvA_allCongr (ctxFreshA_zero bz) (ndProvA_impCongr (ndProvA_iffTrans s1
      (ndProvA_iffSym t1))
      (ndProvA_andCongr
        (ndProvA_allCongr (ctxFreshA_zero uz) (ndProvA_impCongr (ndProvA_iffTrans s2
          (ndProvA_iffSym t2))
          (ndProvA_exCongr (ctxFreshA_zero vz) (ndProvA_andCongr (ndProvA_iffTrans s3
            (ndProvA_iffSym t3))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))
        (ndProvA_allCongr (ctxFreshA_zero vz) (ndProvA_impCongr (ndProvA_iffTrans s3
          (ndProvA_iffSym t3))
          (ndProvA_exCongr (ctxFreshA_zero uz) (ndProvA_andCongr (ndProvA_iffTrans s2
            (ndProvA_iffSym t2))
            (ndProvA_iffTrans s4 (ndProvA_iffSym t4))))))))
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans hb_mid1 (ndProvA_iffTrans ha_mid
    (ndProvA_iffTrans hb_mid2 h2)))

theorem ndProvA_foIsBisimA_rename (Ax : PAM M → Prop) (r r₀ : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foIsBisimA r₀)) (foIsBisimA (rEval r r₀))) := by
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foIsBisimA r₀))
      (foIsBisimVA (rEval r r₀) (rEval r (r₀ + 1)) (rEval r (r₀ + 2)) (rEval r (r₀ +
        3)) (rEval r (r₀ + 4)))) := by
    simp only [foIsBisimA, foIsBisimVA, renameA_all, renameA_imp, renameA_and, renameA_ex]
    exact ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_allCongr (ctxFreshA_zero _)
      (ndProvA_impCongr (ndProvA_foPairInA_rename Ax r r₀ _ _)
        (ndProvA_andCongr
          (ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (ndProvA_foMemSA_rename Ax r _ _)
            (ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r _ _)
              (ndProvA_foPairInA_rename Ax r r₀ _ _)))))
          (ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (ndProvA_foMemSA_rename Ax r _ _)
            (ndProvA_exCongr (ctxFreshA_zero _) (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r _ _)
              (ndProvA_foPairInA_rename Ax r r₀ _ _))))))))
  have hinj := rEval_inj r
  refine ndProvA_iffTrans h1 (foIsBisimVA_any_iff Ax (rEval r r₀) (rEval r (r₀ + 1))
    (rEval r (r₀ + 2)) (rEval r (r₀ + 3)) (rEval r (r₀ + 4))
    (hinj.ne (ne_of_lt (lt_succ_self_pam r₀)))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 2))))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 3))))
    (hinj.ne (ne_of_lt (lt_add_pos_pam r₀ (by decide : 0 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 2))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 3))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by
      decide : 1 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 2 < 3))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 2 < 4))))
    (hinj.ne (ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl r₀) (by decide : 3 < 4)))))

private theorem hasBoundA_foIsBisimA_of_le {v r : PAM M} (hv : v ≤ r) :
    hasBoundA v (foIsBisimA r) = 0 := by
  have h1 : v < r + 1 := lt_of_le_of_lt hv (lt_succ_self_pam r)
  have h2 : v < r + 2 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 2))
  have h3 : v < r + 3 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 3))
  have h4 : v < r + 4 := lt_of_le_of_lt hv (lt_add_pos_pam r (by decide : 0 < 4))
  simp [foIsBisimA, foIsBisimVA, hasBoundA_all, hasBoundA_imp, hasBoundA_and, hasBoundA_ex,
    ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4,
    hasBoundA_foPairInA_of_lt (le_trans hv (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt h3) (le_max_left _ _)),
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt h4) (le_max_left _ _))]

private theorem ndProvA_substA_foIsBisimA (Ax : PAM M → Prop) (u v r : PAM M)
    (hv : freshVarA (foIsBisimA r) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foIsBisimA r)) (foIsBisimA (if r = u then v else r))) := by
  by_cases hur : u = r
  · subst hur
    let a := u + 1; let b := u + 2; let x := u + 3; let y := u + 4
    have hua : a ≠ u := ne_of_gt (lt_succ_self_pam u)
    have hub : b ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 2))
    have hux : x ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 3))
    have huy : y ≠ u := ne_of_gt (lt_add_pos_pam u (by decide : 0 < 4))
    have hfr_p1 : freshVarA (foPairInA u a b) < v := by
      have hle : freshVarA (foPairInA u a b) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact lt_of_le_of_lt hle hv
    have hfr_m1 : freshVarA (foMemSA x a) < v := by
      have hle : freshVarA (foMemSA x a) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact lt_of_le_of_lt hle hv
    have hfr_m2 : freshVarA (foMemSA y b) < v := by
      have hle : freshVarA (foMemSA y b) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact lt_of_le_of_lt hle hv
    have hfr_p2 : freshVarA (foPairInA u x y) < v := by
      have hle : freshVarA (foPairInA u x y) ≤ freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and,
          freshVarA_ex]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_max_right _ _)))))))
      exact lt_of_le_of_lt hle hv
    have hva : v ≠ a := by
      have hla : a < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all]
        exact lt_of_lt_of_le (lt_succ_self_pam a) (le_max_left _ _)
      exact ne_of_gt (lt_trans hla hv)
    have hvb : v ≠ b := by
      have hlb : b < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all]
        exact lt_of_lt_of_le (lt_succ_self_pam b) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact ne_of_gt (lt_trans hlb hv)
    have hvx : v ≠ x := by
      have hlx : x < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact lt_of_lt_of_le (lt_succ_self_pam x) (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact ne_of_gt (lt_trans hlx hv)
    have hvy : v ≠ y := by
      have hly : y < freshVarA (foIsBisimA u) := by
        simp only [foIsBisimA, foIsBisimVA, freshVarA_all, freshVarA_imp, freshVarA_and]
        exact lt_of_lt_of_le (lt_succ_self_pam y) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_max_right _ _)))))
      exact ne_of_gt (lt_trans hly hv)
    have hs1 : NDProvA Ax 0 (fIffA (substA u v (foPairInA u a b)) (foPairInA v a b)) := by
      simpa only [↓reduceIte, ite_eq_right hua,
        ite_eq_right hub] using ndProvA_substA_foPairInA Ax u v u a b hfr_p1
    have hs2 : NDProvA Ax 0 (fIffA (substA u v (foMemSA x a)) (foMemSA x a)) := by
      simpa only [ite_eq_right hux, ite_eq_right hua] using ndProvA_substA_foMemSA Ax u v x a hfr_m1
    have hs3 : NDProvA Ax 0 (fIffA (substA u v (foMemSA y b)) (foMemSA y b)) := by
      simpa only [ite_eq_right huy, ite_eq_right hub] using ndProvA_substA_foMemSA Ax u v y b hfr_m2
    have hs4 : NDProvA Ax 0 (fIffA (substA u v (foPairInA u x y)) (foPairInA v x y)) := by
      simpa only [↓reduceIte, ite_eq_right hux,
        ite_eq_right huy] using ndProvA_substA_foPairInA Ax u v u x y hfr_p2
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foIsBisimA u)) (foIsBisimVA v a b x y)) := by
      rw [show foIsBisimA u = foIsBisimVA u a b x y from rfl]
      simp only [foIsBisimVA, substA_all, substA_imp, substA_and, substA_ex_ite,
        ite_eq_right hua, ite_eq_right hub, ite_eq_right hux, ite_eq_right huy]
      exact ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_allCongr (ctxFreshA_zero b)
        (ndProvA_impCongr hs1 (ndProvA_andCongr
          (ndProvA_allCongr (ctxFreshA_zero x) (ndProvA_impCongr hs2
            (ndProvA_exCongr (ctxFreshA_zero y) (ndProvA_andCongr hs3 hs4))))
          (ndProvA_allCongr (ctxFreshA_zero y) (ndProvA_impCongr hs3
            (ndProvA_exCongr (ctxFreshA_zero x) (ndProvA_andCongr hs2 hs4)))))))
    have hab' : a ≠ b :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 2))
    have hax' : a ≠ x :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 3))
    have hay' : a ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by
      decide : 1 < 4))
    have hbx' : b ≠ x :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 2 < 3))
    have hby' : b ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 2 < 4))
    have hxy' : x ≠ y :=
      ne_of_lt
      (by simpa only [Nat.cast_ofNat] using add_lt_add_nat_pam (le_refl u) (by decide : 3 < 4))
    rw [ite_eq_left rfl]
    exact ndProvA_iffTrans hstep
      (foIsBisimVA_any_iff Ax v a b x y hva hvb hvx hvy hab' hax' hay' hbx' hby' hxy')
  · have hf : hasFreeA u (foIsBisimA r) = 0 := by
      simp only [hasFreeA_foIsBisimA, bEqA_zero_iff]
      exact hur
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right (Ne.symm hur)]
    exact ndProvA_iffRefl Ax 0 _

private theorem foBisimA_any_iff (Ax : PAM M → Prop) (r x y : PAM M) (hrx : r ≠ x) (hry : r ≠ y) :
    NDProvA Ax 0 (fIffA (fExA r (fAndA (foIsBisimA r) (foPairInA r x y))) (foBisimA x y)) := by
  let r' := max x y + 1
  have hr'x : r' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hr'y : r' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have hbL : hasBoundA r (fAndA (foIsBisimA r) (foPairInA r x y)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foIsBisimA_of_le (le_refl r),
      hasBoundA_foPairInA_of_lt (le_max_left r (max x y))]
  have hbR : hasBoundA r' (fAndA (foIsBisimA r') (foPairInA r' x y)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foIsBisimA_of_le (le_refl r'),
      hasBoundA_foPairInA_of_lt (le_max_left r' (max x y))]
  refine ndProvA_ex_alpha_iff hbL hbR fun w hw1 hw2 ↦ ?_
  rw [freshVarA_and] at hw1 hw2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foIsBisimA Ax r w r (lt_of_le_of_lt (le_max_left _ _) hw1)
  have h2 := ndProvA_substA_foPairInA Ax r w r x y (lt_of_le_of_lt (le_max_right _ _) hw1)
  have h3 := ndProvA_substA_foIsBisimA Ax r' w r' (lt_of_le_of_lt (le_max_left _ _) hw2)
  have h4 := ndProvA_substA_foPairInA Ax r' w r' x y (lt_of_le_of_lt (le_max_right _ _) hw2)
  simp only [↓reduceIte, ite_eq_right hrx.symm, ite_eq_right hry.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hr'x.symm, ite_eq_right hr'y.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foBisimA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foBisimA x y)) (foBisimA (rEval r x) (rEval r y))) := by
  let r₀ := max x y + 1
  have hrx : r₀ ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hry : r₀ ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foBisimA x y))
      (fExA (rEval r r₀) (fAndA (foIsBisimA (rEval r r₀)) (foPairInA (rEval r r₀) (rEval r x)
        (rEval r y))))) := by
    simp only [foBisimA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foIsBisimA_rename Ax r r₀) (ndProvA_foPairInA_rename Ax r r₀ x y))
  exact ndProvA_iffTrans h1 (foBisimA_any_iff Ax (rEval r r₀) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hrx) ((rEval_inj r).ne hry))

theorem hasBoundA_foBisimA_of_le {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foBisimA x y) = 0 := by
  let r := max x y + 1
  have hvr : v < r := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvr,
    hasBoundA_foIsBisimA_of_le (le_of_lt hvr),
    hasBoundA_foPairInA_of_lt (le_trans hv (le_max_right r (max x y)))]

theorem ndProvA_substA_foBisimA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foBisimA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foBisimA x y))
      (foBisimA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let r := max x y + 1
    have hur : r ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hrx : x < r := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hry : y < r := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
    have hfr_i : freshVarA (foIsBisimA r) ≤ freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfr_p : freshVarA (foPairInA r x y) ≤ freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hr_lt : r < freshVarA (foBisimA x y) := by
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl,
        freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam r) (le_max_left _ _)
    have hvr : r ≠ v := ne_of_lt (lt_trans hr_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foBisimA x y))
        (fExA r (fAndA (foIsBisimA r) (foPairInA r (if x = u then v else x) (if y =
          u then v else y))))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foIsBisimA r)) (foIsBisimA r)) := by
        simpa only [ite_eq_right hur] using ndProvA_substA_foIsBisimA Ax u v r
          (lt_of_le_of_lt hfr_i hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foPairInA r x y))
          (foPairInA r (if x = u then v else x) (if y = u then v else y))) := by
        simpa only [ite_eq_right hur] using ndProvA_substA_foPairInA Ax u v r x y
          (lt_of_le_of_lt hfr_p hv)
      rw [show foBisimA x y = fExA r (fAndA (foIsBisimA r) (foPairInA r x y)) from rfl]
      rw [substA_ex_ite, ite_eq_right hur, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero r) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foBisimA_any_iff Ax r _ _ ?_ ?_)
    · split_ifs <;> [exact hvr; exact ne_of_gt hrx]
    · split_ifs <;> [exact hvr; exact ne_of_gt hry]
  · push Not at hu
    have hf : hasFreeA u (foBisimA x y) = 0 := by
      simp [hasFreeA_foBisimA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

theorem foMemQA_any_iff (Ax : PAM M → Prop) (u x y : PAM M) (hux : u ≠ x) (huy : u ≠ y) :
    NDProvA Ax 0 (fIffA (fExA u (fAndA (foMemSA u y) (foBisimA x u))) (foMemQA x y)) := by
  let u' := max x y + 1
  have hu'x : u' ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hu'y : u' ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have hbL : hasBoundA u (fAndA (foMemSA u y) (foBisimA x u)) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u y),
      hasBoundA_foBisimA_of_le (le_max_right x u)]
  have hbR : hasBoundA u' (fAndA (foMemSA u' y) (foBisimA x u')) = 0 := by
    simp [hasBoundA_and, hasBoundA_foMemSA_of_lt (le_max_left u' y),
      hasBoundA_foBisimA_of_le (le_max_right x u')]
  refine ndProvA_ex_alpha_iff hbL hbR fun w hw1 hw2 ↦ ?_
  rw [freshVarA_and] at hw1 hw2
  rw [substA_and, substA_and]
  have h1 := ndProvA_substA_foMemSA Ax u w u y (lt_of_le_of_lt (le_max_left _ _) hw1)
  have h2 := ndProvA_substA_foBisimA Ax u w x u (lt_of_le_of_lt (le_max_right _ _) hw1)
  have h3 := ndProvA_substA_foMemSA Ax u' w u' y (lt_of_le_of_lt (le_max_left _ _) hw2)
  have h4 := ndProvA_substA_foBisimA Ax u' w x u' (lt_of_le_of_lt (le_max_right _ _) hw2)
  simp only [↓reduceIte, ite_eq_right huy.symm, ite_eq_right hux.symm] at h1 h2
  simp only [↓reduceIte, ite_eq_right hu'y.symm, ite_eq_right hu'x.symm] at h3 h4
  exact ndProvA_andCongr (ndProvA_iffTrans h1 (ndProvA_iffSym h3))
    (ndProvA_iffTrans h2 (ndProvA_iffSym h4))

theorem ndProvA_foMemQA_rename (Ax : PAM M → Prop) (r x y : PAM M) :
    NDProvA Ax 0 (fIffA (renameA r (foMemQA x y)) (foMemQA (rEval r x) (rEval r y))) := by
  let u := max x y + 1
  have hux : u ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have huy : u ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _))
  have h1 : NDProvA Ax 0 (fIffA (renameA r (foMemQA x y))
      (fExA (rEval r u) (fAndA (foMemSA (rEval r u) (rEval r y)) (foBisimA (rEval r x)
        (rEval r u))))) := by
    simp only [foMemQA, renameA_ex, renameA_and]
    exact ndProvA_exCongr (ctxFreshA_zero _)
      (ndProvA_andCongr (ndProvA_foMemSA_rename Ax r u y) (ndProvA_foBisimA_rename Ax r x u))
  exact ndProvA_iffTrans h1 (foMemQA_any_iff Ax (rEval r u) (rEval r x) (rEval r y)
    ((rEval_inj r).ne hux) ((rEval_inj r).ne huy))

end BisimRename

end OpenTuring.Theory.ZF.ORear.Internal
