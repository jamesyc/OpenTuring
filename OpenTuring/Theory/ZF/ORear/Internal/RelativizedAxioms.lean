/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.DecodeCGB2

/-! Validate the relativized logical axioms. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

section Axioms

variable {M : Type} [PAStructure M] [PAModel M]

theorem axWrapA (kS : StagesKitA M) {K c vs S : PAM M} (hc : c ≤ K)
    (hvs : ∀ v : PAM M, fListHasA v vs = 1 → v < K)
    (hS : ∀ v : PAM M, hasFreeA v (cgbDecA c) = 1 → fListHasA v S = 1)
    (hd : NDProvA (ZFAxA (M := M)) (wfMapA K vs) (cgbRelA K c)) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K c) := by
  refine ndDischargeListA kS S (cgbRelA K c) vs hvs (fun v hv hf ↦ ?_) ?_
  · rw [cgbRelA_hasFree hc (hvs v hv)] at hf
    exact hS v hf
  · refine ndProvA_weaken (fun ψ hψ ↦ ?_) hd
    rw [wfMapA_append]
    exact fListHasA_append_left ψ _ _ hψ

/-- `A5'`: Quantifier swap `∀d∀a φ → ∀a∀d φ` relativized to `fWFA K`. -/
theorem ax_A5A (K a d h : PAM M) (hK : cAxA5'A (PAM M) a d h ≤ K) :
    NDProvA (ZFAxA (M := M)) 0 (cgbRelA K (cAxA5'A (PAM M) a d h)) := by
  have ha : a < K := by
    have h1 : a < cQA (PAM M) a h := left_lt_cQA a h
    have h2 : cQA (PAM M) a h < cQA (PAM M) d (cQA (PAM M) a h) := right_lt_cQA d (cQA (PAM M) a h)
    have h3 : cQA (PAM M) d (cQA (PAM M) a h) ≤ cAxA5'A (PAM M) a d h := by
      unfold cAxA5'A; exact left_le_cIA _ _
    exact lt_of_lt_of_le (lt_trans h1 h2) (le_trans h3 hK)
  have hd : d < K := by
    have h1 : d < cQA (PAM M) d h := left_lt_cQA d h
    have h2 : cQA (PAM M) d h < cQA (PAM M) a (cQA (PAM M) d h) := right_lt_cQA a (cQA (PAM M) d h)
    have h3 : cQA (PAM M) a (cQA (PAM M) d h) ≤ cAxA5'A (PAM M) a d h := by
      unfold cAxA5'A; exact right_le_cIA _ _
    exact lt_of_lt_of_le (lt_trans h1 h2) (le_trans h3 hK)
  have hne : ¬ (cQA (PAM M) d (cQA (PAM M) a h) = 0 ∧ cQA (PAM M) a (cQA (PAM M) d h) = 0) :=
    fun ⟨h1, _⟩ ↦ cQA_ne_zero d (cQA (PAM M) a h) h1
  unfold cAxA5'A
  rw [cgbRelA_cI' hne, cgbRelA_cQ, cgbRelA_cQ, cgbRelA_cQ, cgbRelA_cQ]
  by_cases had : a = d
  · subst had; exact ndProvA_id _ 0 _
  · refine ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_) (ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_)
        (ndProvA_impI ?_))))
    · rw [ctxMemA_cons_iff] at hψ
      rcases hψ with rfl | h0
      · simp only [hasFreeA_all_zero, hasFreeA_imp_zero]
        exact Or.inr ⟨fWFA_hasFree had ha, Or.inl trivial⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · rw [ctxMemA_cons_iff] at hψ
      rcases hψ with rfl | hψ'
      · exact fWFA_hasFree (Ne.symm had) hd
      · rw [ctxMemA_cons_iff] at hψ'
        rcases hψ' with rfl | h0
        · simp only [hasFreeA_all_zero]; exact Or.inl trivial
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · exact ndProvA_impE
        (ndProvA_allE_same_any paDef_zfAxA _
          (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp0A))
        hyp1A

/-- `A7`: Łukasiewicz tautology relativized to `fWFA K`. -/
theorem ax_A7A (K a d h u : PAM M) :
    NDProvA (ZFAxA (M := M)) 0 (cgbRelA K (cAxA7A (PAM M) a d h u)) := by
  unfold cAxA7A
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ 0)) (ndProvA_impI ?_)
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ _)) (ndProvA_impI ?_)
  refine ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K _ _ _)) (ndProvA_impI ?_)
  refine ndProvA_byContra ?_
  let Γb := fConsA (fNegA (cgbRelA K a)) (fConsA (cgbRelA K h)
    (fConsA (cgbRelA K (cIA (PAM M) d a)) (fConsA (cgbRelA K (cIA (PAM M) (cIA (PAM M) a u) d)) 0)))
  have hY1 : NDProvA (ZFAxA (M := M)) Γb (fImpA (cgbRelA K d) (cgbRelA K a)) :=
    ndProvA_impE (ndProvA_iffE1 (cgbRelA_cI_iff K d a Γb)) hyp2A
  have hX2 : NDProvA (ZFAxA (M := M)) Γb (fImpA (cgbRelA K (cIA (PAM M) a u)) (cgbRelA K d)) :=
    ndProvA_impE (ndProvA_iffE1 (cgbRelA_cI_iff K (cIA (PAM M) a u) d Γb)) hyp3A
  have hX1 : NDProvA (ZFAxA (M := M)) Γb (cgbRelA K (cIA (PAM M) a u)) :=
    ndProvA_impE (ndProvA_iffE2 (cgbRelA_cI_iff K a u Γb))
      (ndProvA_impI (ndProvA_absurd hyp0A hyp1A))
  exact ndProvA_notE hyp0A (ndProvA_impE hY1 (ndProvA_impE hX2 hX1))

/-- `A16`: Relativized quantified excluded middle (under `fWFA K h`). -/
theorem ax_A16A (kS : StagesKitA M) (K a d h : PAM M) (hK0 : cAxA16A (PAM M) a d h ≤ K)
    (S : PAM M) (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxA16A (PAM M) a d h)) = 1 →
      fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxA16A (PAM M) a d h)) := by
  have hh : h < K := by
    have h1 := left_lt_cQA h (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) h a) (cFA (PAM M))) d)
    have h2 : cQA (PAM M) h (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) h a) (cFA (PAM M))) d) ≤
        cAxA16A (PAM M) a d h := by
      unfold cAxA16A; exact left_le_cIA _ _
    exact lt_of_lt_of_le h1 (le_trans h2 hK0)
  refine axWrapA kS (vs := fConsA h 0) hK0 (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hh
  · rw [wfMapA_cons, wfMapA_zero]
    unfold cAxA16A
    simp only [cgbRelA_cI_eq, cgbRelA_cQ, cgbRelA_cF]
    generalize cgbRelA K a = Ta
    generalize cgbRelA K d = Td
    have L : NDProvA (ZFAxA (M := M)) 0
        (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) Td)))
          (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) (fAllA h (fImpA (fWFA K h) Td)))) := by
      refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_) (ndProvA_impI ?_)))
      · rw [ctxMemA_cons_iff] at hψ
        rcases hψ with rfl | hψ'
        · simp only [hasFreeA_neg, hasFreeA_all_zero]; exact Or.inl trivial
        · rw [ctxMemA_cons_iff] at hψ'
          rcases hψ' with rfl | h0
          · simp only [hasFreeA_all_zero]; exact Or.inl trivial
          · exact False.elim ((ctxMemA_zero_iff _).mp h0)
      · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp0A) hyp1A
    refine ndProvA_impI (ndProvA_impI (ndProvA_byContra ?_))
    have hnZ : NDProvA (ZFAxA (M := M))
        (fConsA (fNegA Ta) (fConsA (fNegA (fAllA h (fImpA (fWFA K h) Td)))
          (fConsA (fAllA h (fImpA (fWFA K h) (fImpA (fNegA (fAllA h (fImpA (fWFA K h) Ta))) Td)))
            (fConsA (fWFA K h) 0))))
        (fNegA (fAllA h (fImpA (fWFA K h) Ta))) :=
      ndProvA_notI (ndProvA_notE hyp1A
        (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp0A) hyp4A))
    exact ndProvA_notE hyp1A (ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ L) hyp2A) hnZ)

/-- `A2`: Relativized `∃h, d = h` (under `fWFA K d`). -/
theorem ax_A2A (kS : StagesKitA M) (K d h : PAM M) (hK0 : cAxA2A (PAM M) d h ≤ K)
    (S : PAM M) (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxA2A (PAM M) d h)) = 1 →
      fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxA2A (PAM M) d h)) := by
  have hQ : cQA (PAM M) h (cEA (PAM M) d h) ≤ cAxA2A (PAM M) d h := by
    unfold cAxA2A; exact left_le_cIA _ _
  have hd : d < K :=
    lt_of_lt_of_le (lt_trans (left_lt_cEA d h) (right_lt_cQA h (cEA (PAM M) d h)))
      (le_trans hQ hK0)
  have hh : h < K := lt_of_lt_of_le (left_lt_cQA h (cEA (PAM M) d h)) (le_trans hQ hK0)
  refine axWrapA kS (vs := fConsA d 0) hK0 (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hd
  · rw [wfMapA_cons, wfMapA_zero]
    unfold cAxA2A
    simp only [cgbRelA_cI_eq, cgbRelA_cQ, cgbRelA_cE, cgbRelA_cF]
    refine ndProvA_impI ?_
    have hb1 : hasBoundA h (fImpA (fWFA K h) (fNegA (fEqA d h))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hh, and_self]
    have hb2 : hasBoundA d (fImpA (fWFA K h) (fNegA (fEqA d h))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hd, and_self]
    have he := ndProvA_allE (x := h) (y := d) hb1 hb2
      (hyp0A (Ax := ZFAxA (M := M)) (Γ := fConsA (fWFA K d) 0))
    rw [substA_imp, fWFA_subst_self d hh, substA_neg, substA_eq, ite_eq_left (rfl : h = h),
      ite_self] at he
    exact ndProvA_notE (ndProvA_impE he hyp1A) (ndProvA_eqRefl _ _ d)
end Axioms

end OpenTuring.Theory.ZF.ORear.Internal
