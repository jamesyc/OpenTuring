/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.PredicateReplacement

/-! Transport the predicate replacement proof through internal substitution. -/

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

/-! ### 5b. Internal `nd_repA` via `(P)` + `rBlockSwapA` + `ndProvA_foBisimInterp_swap` -/

section RepInternal

variable {M : Type} [PAStructure M] [PAModel M]

private theorem ndProvA_weaken1 {Ax : PAM M → Prop} {Γ ψ φ : PAM M}
    (hd : NDProvA Ax Γ φ) : NDProvA Ax (fConsA ψ Γ) φ :=
  ndProvA_weaken (ctxSubsetA_cons_tail ψ Γ) hd

private theorem hasBoundA_subst2A_eq (v d h x y φ : PAM M) :
    hasBoundA v (subst2A d h x y φ) = hasBoundA v φ := by
  simp only [subst2A, hasBoundA_substA]

private theorem foFormulaPToA_iff (φ ψ : FOFormulaP) :
    (foFormulaPToA (φ.iff ψ) : PAM M) = fIffA (foFormulaPToA φ) (foFormulaPToA ψ) := by
  simp only [FOFormulaP.iff, fIffA, foFormulaPToA_and, foFormulaPToA]

private theorem instPredA_repPred (d₀ h₀ tmpl : PAM M) (a b : ℕ) :
    instPredA 0 d₀ h₀ tmpl (foFormulaPToA (repPred a b)) =
      subst2A d₀ h₀ (a : PAM M) (b : PAM M) tmpl := by
  rw [repPred, foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
  rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm,
      fListGetA_listNatToA [a, b] 0 (by simp),
      show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm,
      fListGetA_listNatToA [a, b] 1 (by simp)]
  rfl

private theorem hasBoundA_foMemQA_of_le {v x y : PAM M} (hv : v ≤ max x y) :
    hasBoundA v (foMemQA x y) = 0 := by
  let u := max x y + 1
  have hvu : v < u := lt_of_le_of_lt hv (lt_succ_self_pam _)
  rw [show foMemQA x y = fExA u (fAndA (foMemSA u y) (foBisimA x u)) from rfl]
  simp [hasBoundA_ex, hasBoundA_and, ne_of_lt hvu,
    hasBoundA_foMemSA_of_lt (le_trans (le_of_lt hvu) (le_max_left _ _)),
    hasBoundA_foBisimA_of_le (le_trans (le_of_lt hvu) (le_max_right _ _))]

private theorem ndProvA_substA_foMemQA (Ax : PAM M → Prop) (u v x y : PAM M)
    (hv : freshVarA (foMemQA x y) < v) :
    NDProvA Ax 0 (fIffA (substA u v (foMemQA x y))
      (foMemQA (if x = u then v else x) (if y = u then v else y))) := by
  by_cases hu : u = x ∨ u = y
  · have hle : u ≤ max x y := hu.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
    let w := max x y + 1
    have huw : w ≠ u := ne_of_gt (lt_of_le_of_lt hle (lt_succ_self_pam _))
    have hxw : x < w := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
    have hyw : y < w := lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)
    have hfr_m : freshVarA (foMemSA w y) ≤ freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfr_b : freshVarA (foBisimA x w) ≤ freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        freshVarA_ex, freshVarA_and]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hw_lt : w < freshVarA (foMemQA x y) := by
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl, freshVarA_ex]
      exact lt_of_lt_of_le (lt_succ_self_pam w) (le_max_left _ _)
    have hvw : w ≠ v := ne_of_lt (lt_trans hw_lt hv)
    have hstep : NDProvA Ax 0 (fIffA (substA u v (foMemQA x y))
        (fExA w (fAndA (foMemSA w (if y = u then v else y)) (foBisimA (if x =
          u then v else x) w)))) := by
      have hs1 : NDProvA Ax 0 (fIffA (substA u v (foMemSA w y))
          (foMemSA w (if y = u then v else y))) := by
        simpa only [ite_eq_right huw] using ndProvA_substA_foMemSA Ax u v w y
          (lt_of_le_of_lt hfr_m hv)
      have hs2 : NDProvA Ax 0 (fIffA (substA u v (foBisimA x w))
          (foBisimA (if x = u then v else x) w)) := by
        simpa only [ite_eq_right huw] using ndProvA_substA_foBisimA Ax u v x w
          (lt_of_le_of_lt hfr_b hv)
      rw [show foMemQA x y = fExA w (fAndA (foMemSA w y) (foBisimA x w)) from rfl,
        substA_ex_ite, ite_eq_right huw, substA_and]
      exact ndProvA_exCongr (ctxFreshA_zero w) (ndProvA_andCongr hs1 hs2)
    refine ndProvA_iffTrans hstep (foMemQA_any_iff Ax w _ _ ?_ ?_)
    · split_ifs <;> [exact hvw; exact ne_of_gt hxw]
    · split_ifs <;> [exact hvw; exact ne_of_gt hyw]
  · push Not at hu
    have hf : hasFreeA u (foMemQA x y) = 0 := by
      simp [hasFreeA_foMemQA, bOrA_zero_iff, bEqA_zero_iff, hu.1, hu.2]
    rw [substA_noop_of_hasFreeA_zero hf, ite_eq_right hu.1.symm, ite_eq_right hu.2.symm]
    exact ndProvA_iffRefl Ax 0 _

private theorem noPredA_foEmptyA (e : PAM M) : noPredA (foEmptyA e) = 1 := by
  simp [foEmptyA, noPredA_all, noPredA_neg, one_ne_zero_pam]

private theorem noPredA_foSingMA (w x : PAM M) : noPredA (foSingMA w x) = 1 := by
  simp only [foSingMA, noPredA_all]
  exact noPredA_iff_eq_one (noPredA_mem _ _) (noPredA_eq _ _)

private theorem noPredA_foPairMA (p x y : PAM M) : noPredA (foPairMA p x y) = 1 := by
  simp only [foPairMA, noPredA_all]
  exact noPredA_iff_eq_one (noPredA_mem _ _)
    (by simp [fOrA, noPredA_imp, noPredA_neg, bAndA, one_ne_zero_pam])

private theorem noPredA_foKPairMA (p x y : PAM M) : noPredA (foKPairMA p x y) = 1 := by
  dsimp only [foKPairMA]
  exact noPredA_ex_eq_one (noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foSingMA _ _)
    (noPredA_and_eq_one (noPredA_foPairMA _ _ _) (noPredA_foPairMA _ _ _))))

private theorem noPredA_foMemSA (x y : PAM M) : noPredA (foMemSA x y) = 1 := by
  dsimp only [foMemSA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foSingMA _ _) (noPredA_mem _ _))

private theorem noPredA_foPairInA (r a b : PAM M) : noPredA (foPairInA r a b) = 1 := by
  dsimp only [foPairInA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foKPairMA _ _ _) (noPredA_foMemSA _ _))

private theorem noPredA_foIsBisimA (r : PAM M) : noPredA (foIsBisimA r) = 1 := by
  simp only [foIsBisimA, foIsBisimVA, noPredA_all, noPredA_imp]
  have h1 := noPredA_foPairInA r (r + 1) (r + 2)
  have h2 := noPredA_foMemSA (r + 3) (r + 1)
  have h3 := noPredA_foMemSA (r + 4) (r + 2)
  have h4 := noPredA_foPairInA r (r + 3) (r + 4)
  have h5 := noPredA_foMemSA (r + 4) (r + 2)
  have h6 := noPredA_foMemSA (r + 3) (r + 1)
  have hL : noPredA (fAllA (r + 3) (fImpA (foMemSA (r + 3) (r + 1))
      (fExA (r + 4) (fAndA (foMemSA (r + 4) (r + 2)) (foPairInA r (r + 3) (r + 4)))))) = 1 := by
    simp [noPredA_all, noPredA_imp, h2, noPredA_ex_eq_one (noPredA_and_eq_one h3 h4), bAndA,
      one_ne_zero_pam]
  have hR : noPredA (fAllA (r + 4) (fImpA (foMemSA (r + 4) (r + 2))
      (fExA (r + 3) (fAndA (foMemSA (r + 3) (r + 1)) (foPairInA r (r + 3) (r + 4)))))) = 1 := by
    simp [noPredA_all, noPredA_imp, h5, noPredA_ex_eq_one (noPredA_and_eq_one h6 h4), bAndA,
      one_ne_zero_pam]
  simp [h1, noPredA_and_eq_one hL hR, bAndA, one_ne_zero_pam]

private theorem noPredA_foBisimA (x y : PAM M) : noPredA (foBisimA x y) = 1 := by
  dsimp only [foBisimA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foIsBisimA _) (noPredA_foPairInA _ _ _))

private theorem noPredA_foMemQA (x y : PAM M) : noPredA (foMemQA x y) = 1 := by
  dsimp only [foMemQA]
  exact noPredA_ex_eq_one (noPredA_and_eq_one (noPredA_foMemSA _ _) (noPredA_foBisimA _ _))

private theorem noPredA_foBisimInterp_interpA (φ : PAM M) (hp : noPredA φ = 1) :
    noPredA ((foBisimInterp M).interpA φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ noPredA φ₀ = 1 →
    noPredA ((foBisimInterp M).interpA φ₀) = 1) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_eq (paFun_noPredA ((foBisimInterp M).paFun_interpA (paFun_proj 0))) (paFun_const 1))
  refine strong_ind1 hdef (fun c ih hpc ↦ ?_) φ hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [(foBisimInterp M).interpA_of_fTag_zero hz]; exact noPredA_bot
  · rw [h, (foBisimInterp M).interpA_eq]; exact noPredA_foBisimA _ _
  · rw [h, (foBisimInterp M).interpA_mem]; exact noPredA_foMemQA _ _
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, (foBisimInterp M).interpA_imp, noPredA_imp, ih _ hlt1 hp1, ih _ hlt2 hp2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, (foBisimInterp M).interpA_all, noPredA_all]
    exact ih _ hlt2 hpc

private theorem fListRenameA_ext {r₁ r₂ xs : PAM M}
    (h : ∀ v, fListHasA v xs ≠ 0 → rEval r₁ v = rEval r₂ v) :
    fListRenameA r₁ xs = fListRenameA r₂ xs := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦
      (∀ v, fListHasA v xs₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      fListRenameA r₁ xs₀ = fListRenameA r₂ xs₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_proj (Fin.last 1)))
          (paFun_rEval (paFun_const r₂) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_fListRenameA (paFun_const r₁) (paFun_proj 0))
        (paFun_fListRenameA (paFun_const r₂) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) xs h
  by_cases h0 : c = 0
  · subst h0; simp [fListRenameA_zero]
  · rw [fConsA_eta h0, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (fListHeadA c) = rEval r₂ (fListHeadA c) :=
      hc (fListHeadA c) (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have htl : fListRenameA r₁ (fListTailA c) = fListRenameA r₂ (fListTailA c) :=
      ih (fListTailA c) (fListTailA_lt h0) fun v hv ↦ hc v (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inr hv)
    rw [hhd, htl]

private theorem renameA_ext {r₁ r₂ φ : PAM M}
    (h : ∀ v, usesVarA v φ ≠ 0 → rEval r₁ v = rEval r₂ v) :
    renameA r₁ φ = renameA r₂ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      (∀ v, usesVarA v φ₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      renameA r₁ φ₀ = renameA r₂ φ₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_proj (Fin.last 1)))
          (paFun_rEval (paFun_const r₂) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_renameA (paFun_const r₁) (paFun_proj 0))
        (paFun_renameA (paFun_const r₂) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) φ h
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, renameA_eq, renameA_eq]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inr (by simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_mem, renameA_mem]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inr (by
      simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_pred, renameA_pred]
    congr 1
    exact fListRenameA_ext fun v hv ↦ hc v (by rw [h, usesVarA_pred]; exact hv)
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_imp, renameA_imp]
    rw [ih _ hlt1 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inl hv),
        ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inr hv)]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_all, renameA_all]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inr hv)
    rw [h1, h2]

private theorem fListRenameA_comp {r₁ r₂ r₃ xs : PAM M}
    (h : ∀ v, fListHasA v xs ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) :
    fListRenameA r₁ (fListRenameA r₂ xs) = fListRenameA r₃ xs := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦
      (∀ v, fListHasA v xs₀ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) →
      fListRenameA r₁ (fListRenameA r₂ xs₀) = fListRenameA r₃ xs₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_rEval (paFun_const r₂) (paFun_proj
          (Fin.last 1))))
          (paFun_rEval (paFun_const r₃) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_fListRenameA (paFun_const r₁) (paFun_fListRenameA (paFun_const r₂)
        (paFun_proj 0)))
        (paFun_fListRenameA (paFun_const r₃) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) xs h
  by_cases h0 : c = 0
  · subst h0; simp [fListRenameA_zero]
  · rw [fConsA_eta h0, fListRenameA_cons, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (rEval r₂ (fListHeadA c)) = rEval r₃ (fListHeadA c) :=
      hc (fListHeadA c) (by
        rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
        exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have htl := ih (fListTailA c) (fListTailA_lt h0) fun v hv ↦ hc v (by
      rw [fConsA_eta h0, fListHasA_cons, bOrA_ne_zero_iff_pam]
      exact Or.inr hv)
    rw [hhd, htl]

private theorem renameA_comp {r₁ r₂ r₃ φ : PAM M}
    (h : ∀ v, usesVarA v φ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) :
    renameA r₁ (renameA r₂ φ) = renameA r₃ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      (∀ v, usesVarA v φ₀ ≠ 0 → rEval r₁ (rEval r₂ v) = rEval r₃ v) →
      renameA r₁ (renameA r₂ φ₀) = renameA r₃ φ₀) :=
    paDef_imp
      (paDef_all (paDef_imp
        (paDef_not (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 1)) (paFun_proj 0))
          (paFun_const 0)))
        (paDef_eq (paFun_rEval (paFun_const r₁) (paFun_rEval (paFun_const r₂) (paFun_proj
          (Fin.last 1))))
          (paFun_rEval (paFun_const r₃) (paFun_proj (Fin.last 1))))))
      (paDef_eq (paFun_renameA (paFun_const r₁) (paFun_renameA (paFun_const r₂) (paFun_proj 0)))
        (paFun_renameA (paFun_const r₃) (paFun_proj 0)))
  refine strong_ind1 hdef (fun c ih hc ↦ ?_) φ h
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, renameA_eq, renameA_eq, renameA_eq]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inl (by simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_eq, bOrA_ne_zero_iff_pam]; exact Or.inr (by simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_mem, renameA_mem, renameA_mem]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      hc (fArg2A c)
      (by rw [h, usesVarA_mem, bOrA_ne_zero_iff_pam]; exact Or.inr (by
      simp [bEqA, one_ne_zero_pam]))
    rw [h1, h2]
  · rw [h, renameA_pred, renameA_pred, renameA_pred]
    congr 1
    exact fListRenameA_comp fun v hv ↦ hc v (by rw [h, usesVarA_pred]; exact hv)
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_imp, renameA_imp, renameA_imp]
    rw [ih _ hlt1 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inl hv),
        ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_imp, bOrA_ne_zero_iff_pam]; exact Or.inr hv)]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, renameA_all, renameA_all, renameA_all]
    have h1 :=
      hc (fArg1A c)
      (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inl (by
      simp [bEqA, one_ne_zero_pam]))
    have h2 :=
      ih _ hlt2 fun v hv ↦ hc v (by rw [h, usesVarA_all, bOrA_ne_zero_iff_pam]; exact Or.inr hv)
    rw [h1, h2]

private theorem renameA_rBlockSwapA_invol (len a b φ : PAM M) :
    renameA (rBlockSwapA len a b) (renameA (rBlockSwapA len a b) φ) = φ := by
  rw [renameA_comp (r₃ := 0) (fun v _ ↦ by
    rw [rEval_rBlockSwapA, rEval_rBlockSwapA, blockSwapA_invol, rEval_zero]), renameA_zero]

private theorem substA_eq_renameA_swap {u v φ : PAM M}
    (hbu : hasBoundA u φ = 0) (huv : usesVarA v φ = 0) :
    substA u v φ = renameA (rSwapsA (fConsA (mPair u v) 0)) φ := by
  let r := rSwapsA (fConsA (mPair u v) 0)
  have hdef : PADef1 (fun φ₀ : PAM M ↦
      hasBoundA u φ₀ = 0 → usesVarA v φ₀ = 0 → substA u v φ₀ = renameA r φ₀) :=
    paDef_imp (paDef_eq (paFun_hasBoundA (paFun_const u) (paFun_proj 0)) (paFun_const 0))
      (paDef_imp (paDef_eq (paFun_usesVarA (paFun_const v) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_substA (paFun_const u) (paFun_const v) (paFun_proj 0))
          (paFun_renameA (paFun_const r) (paFun_proj 0))))
  have hev : ∀ a : PAM M, a ≠ v → rEval r a = if a = u then v else a := by
    intro a hav
    simp only [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    by_cases hau : a = u
    · simp [hau]
    · simp [hau, hav]
  refine strong_ind1 hdef (fun c ih hbu₀ huv₀ ↦ ?_) φ hbu huv
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_eq, renameA_eq, hev _ huv₀.1.symm, hev _ huv₀.2.symm]
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_mem, renameA_mem, hev _ huv₀.1.symm, hev _ huv₀.2.symm]
  · rw [h, usesVarA_pred] at huv₀
    rw [h, substA_pred, renameA_pred]
    congr 1
    have hfl : ∀ xs : PAM M, fListHasA v xs = 0 → fListSubstA u v xs = fListRenameA r xs := by
      have hd : PADef1 (fun xs₀ : PAM M ↦
          fListHasA v xs₀ = 0 → fListSubstA u v xs₀ = fListRenameA r xs₀) :=
        paDef_imp (paDef_eq (paFun_fListHasA (paFun_const v) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_fListSubstA (paFun_const u) (paFun_const v) (paFun_proj 0))
            (paFun_fListRenameA (paFun_const r) (paFun_proj 0)))
      refine strong_ind1 hd fun x ihx hx ↦ ?_
      by_cases h0 : x = 0
      · subst h0; simp [fListSubstA_zero, fListRenameA_zero]
      · rw [fConsA_eta h0, fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hx
        rw [fConsA_eta h0, fListSubstA_cons, fListRenameA_cons, hev _ hx.1.symm,
          ihx _ (fListTailA_lt h0) hx.2]
    exact hfl _ huv₀
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbu₀
    rw [h, usesVarA_imp, bOrA_zero_iff] at huv₀
    rw [h, substA_imp, renameA_imp, ih _ hlt1 hbu₀.1 huv₀.1, ih _ hlt2 hbu₀.2 huv₀.2]
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbu₀
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huv₀
    rw [h, substA_all, renameA_all, ite_eq_right hbu₀.1.symm, hev _ huv₀.1.symm,
      ite_eq_right hbu₀.1.symm,
      ih _ hlt2 hbu₀.2 huv₀.2]

private theorem subst2A_eq_renameA_swap2 {d h x y φ : PAM M}
    (hdh : d ≠ h) (hdx : d ≠ x) (hdy : d ≠ y) (hhx : h ≠ x) (hhy : h ≠ y) (hxy : x ≠ y)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hux : usesVarA x φ = 0) (huy : usesVarA y φ = 0) :
    subst2A d h x y φ = renameA (rSwapsA (fConsA (mPair d x) (fConsA (mPair h y) 0))) φ := by
  have hbx : hasBoundA x φ = 0 := hasBoundA_eq_zero_of_usesVarA hux
  have hby : hasBoundA y φ = 0 := hasBoundA_eq_zero_of_usesVarA huy
  let w := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hwd : w ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwh : w ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwx : w ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwy : w ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  rw [subst2A_eq_pivot hdh hwd hwh hwx hwy huw hbd hbh hbx hby]
  let r1 := rSwapsA (fConsA (mPair h w) 0)
  let r2 := rSwapsA (fConsA (mPair d x) 0)
  let r3 := rSwapsA (fConsA (mPair w y) 0)
  have hs1 : substA h w φ = renameA r1 φ := substA_eq_renameA_swap hbh huw
  have hbd1 : hasBoundA d (renameA r1 φ) = 0 := by
    have : d = rEval r1 d := by
      simp [r1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hdh,
      hwd.symm]
    conv_lhs => rw [this]
    rw [hasBoundA_renameA]; exact hbd
  have hux1 : usesVarA x (renameA r1 φ) = 0 := by
    have : x = rEval r1 x := by
      simp [r1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      hhx.symm, hwx.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hux
  have hs2 : substA d x (renameA r1 φ) = renameA r2 (renameA r1 φ) :=
    substA_eq_renameA_swap hbd1 hux1
  have hbw2 : hasBoundA w (renameA r2 (renameA r1 φ)) = 0 := by
    have : w = rEval r2 (rEval r1 h) := by
      simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hwd,
        hwx]
    conv_lhs => rw [this]
    rw [hasBoundA_renameA, hasBoundA_renameA]; exact hbh
  have huy2 : usesVarA y (renameA r2 (renameA r1 φ)) = 0 := by
    have : y = rEval r2 (rEval r1 y) := by
      simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hhy.symm, hwy.symm, hdy.symm, hxy.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA, usesVarA_renameA]; exact huy
  rw [hs1, hs2, substA_eq_renameA_swap hbw2 huy2]
  have hcomp1 :
    renameA r2 (renameA r1 φ) = renameA (rSwapsA (fConsA (mPair d x) (fConsA (mPair h w) 0))) φ :=
    by
    refine renameA_comp fun v hv ↦ ?_
    simp [r1, r2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
  rw [hcomp1]
  refine renameA_comp fun v hv ↦ ?_
  have hvx : v ≠ x := fun h' ↦ hv (h' ▸ hux)
  have hvy : v ≠ y := fun h' ↦ hv (h' ▸ huy)
  have hvw : v ≠ w := fun h' ↦ hv (h' ▸ huw)
  simp only [rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
  by_cases hvd : v = d
  · subst hvd; simp [hdh, hdy, hwd.symm, hwx.symm, hxy]
  · by_cases hvh : v = h
    · subst hvh; simp [hwd, hwx, hdy.symm, hxy.symm]
    · simp [hvd, hvh, hvx, hvy, hvw]

private theorem renameA_subst2A (rArg d h x y φ : PAM M)
    (hdh : d ≠ h) (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    renameA rArg (subst2A d h x y φ) =
      subst2A (rEval rArg d) (rEval rArg h) (rEval rArg x) (rEval rArg y) (renameA rArg φ) := by
  let w := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hwd : w ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwh : w ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwx : w ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hwy : w ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  rw [subst2A_eq_pivot hdh hwd hwh hwx hwy huw hbd hbh hbx hby,
    renameA_substA, renameA_substA, renameA_substA]
  symm
  refine subst2A_eq_pivot
    ((rEval_inj rArg).ne hdh) ((rEval_inj rArg).ne hwd) ((rEval_inj rArg).ne hwh)
    ((rEval_inj rArg).ne hwx) ((rEval_inj rArg).ne hwy) ?_ ?_ ?_ ?_ ?_
  · rw [usesVarA_renameA]; exact huw
  · rw [hasBoundA_renameA]; exact hbd
  · rw [hasBoundA_renameA]; exact hbh
  · rw [hasBoundA_renameA]; exact hbx
  · rw [hasBoundA_renameA]; exact hby

private theorem ndProvA_renameA_interpA (rArg φ : PAM M) (hp : noPredA φ = 1) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA rArg ((foBisimInterp M).interpA φ)) ((foBisimInterp M).interpA
        (renameA rArg φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ noPredA φ₀ = 1 →
      NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA rArg ((foBisimInterp M).interpA φ₀))
               ((foBisimInterp M).interpA (renameA rArg φ₀)))) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0)
        (paFun_fIffA (paFun_renameA (paFun_const rArg) ((foBisimInterp M).paFun_interpA
          (paFun_proj 0)))
          ((foBisimInterp M).paFun_interpA (paFun_renameA (paFun_const rArg) (paFun_proj 0)))))
  refine strong_ind1 hdef (fun c ih hpc ↦ ?_) φ hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [(foBisimInterp M).interpA_of_fTag_zero hz, renameA_bot, renameA_of_fTag_zero hz,
      (foBisimInterp M).interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl _ 0 _
  · rw [h, (foBisimInterp M).interpA_eq, renameA_eq, (foBisimInterp M).interpA_eq]
    exact ndProvA_foBisimA_rename _ rArg (fArg1A c) (fArg2A c)
  · rw [h, (foBisimInterp M).interpA_mem, renameA_mem, (foBisimInterp M).interpA_mem]
    exact ndProvA_foMemQA_rename _ rArg (fArg1A c) (fArg2A c)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, (foBisimInterp M).interpA_imp, renameA_imp, renameA_imp, (foBisimInterp M).interpA_imp]
    exact ndProvA_impCongr (ih _ hlt1 hp1) (ih _ hlt2 hp2)
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, (foBisimInterp M).interpA_all, renameA_all, renameA_all, (foBisimInterp M).interpA_all]
    exact ndProvA_allCongr (ctxFreshA_zero _) (ih _ hlt2 hpc)

private theorem ndProvA_foBisimA_congr {Γ a a' b b' : PAM M}
    (ha : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA a a'))
    (hb : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA b b')) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fIffA (foBisimA a b) (foBisimA a' b')) := by
  refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
  · have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a b) Γ) (foBisimA a' b) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans a a' b))
        (ndProvA_weaken1 ha))
        (ndProvA_hyp (ctxMemA_head _ _))
    have h2 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a b) Γ) (foBisimA b a') :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a' b)) h1
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans b a' b')) h2)
      (ndProvA_weaken1 hb)
  · have ha' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA a' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a a')) (ndProvA_weaken1 ha)
    have hb' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA b' b) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm b b')) (ndProvA_weaken1 hb)
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA a b') :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans a' a b')) ha')
        (ndProvA_hyp (ctxMemA_head _ _))
    have h2 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA a' b') Γ) (foBisimA b' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a b')) h1
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_trans b' a b)) h2) hb'

private theorem ndProvA_foMemQA_congr {Γ a a' b b' : PAM M}
    (ha : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA a a'))
    (hb : NDProvA (CGB2AxNoPredA (M := M)) Γ (foBisimA b b')) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fIffA (foMemQA a b) (foMemQA a' b')) := by
  refine ndProvA_iffI (ndProvA_impI ?_) (ndProvA_impI ?_)
  · have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a b) Γ) (foMemQA a' b) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrL a a' b))
        (ndProvA_weaken1 ha))
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrR b b' a'))
      (ndProvA_weaken1 hb)) h1
  · have ha' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foBisimA a' a) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm a a')) (ndProvA_weaken1 ha)
    have hb' : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foBisimA b' b) :=
      ndProvA_impE (ndProvA_weaken_nil _ (foBisimA_symm b b')) (ndProvA_weaken1 hb)
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foMemQA a' b') Γ) (foMemQA a b') :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrL a' a b')) ha')
        (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (foMemQA_congrR b' b a)) hb') h1

private theorem ndProvA_all_alphaSwap (x y φ : PAM M) (hfy : hasFreeA y φ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA x φ) (fAllA y (renameA (rSwapsA (fConsA (mPair x y) 0)) φ))) := by
  let r := rSwapsA (fConsA (mPair x y) 0)
  let B := max (freshVarA φ) (max x y + 1)
  have hB : freshVarA φ ≤ B := le_max_left _ _
  have hxB : x < B :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (le_max_right _ _)
  have hyB : y < B :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_succ_self_pam _)) (le_max_right _ _)
  have hfa : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA φ (freshAlphaA B φ)) :=
    ndProvA_freshAlpha paDef_cgb2AxNoPredA 0 B φ hB
  have h1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (fAllA x φ) (fAllA x (freshAlphaA B φ))) :=
    ndProvA_allCongr (ctxFreshA_zero x) hfa
  have hbx : hasBoundA x (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hxB
  have hby : hasBoundA y (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hyB
  have hfy' : hasFreeA y (freshAlphaA B φ) = 0 := by rw [hasFreeA_freshAlphaA hB]; exact hfy
  have huy' : usesVarA y (freshAlphaA B φ) = 0 := by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, hfy', hby]; simp [bOrA]
  have h2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA x (freshAlphaA B φ)) (fAllA y (substA x y (freshAlphaA B φ)))) :=
    ndProvA_alphaRename 0 x y (freshAlphaA B φ) hbx hby huy'
  rw [substA_eq_renameA_swap hbx huy'] at h2
  have h3r : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (freshAlphaA B φ)) (renameA r φ)) := by
    have := ndProvA_rename_cgb2NoPred r 0 _ (ndProvA_iffSym hfa)
    simpa only [ctxMapRenameA_zero, renameA_iff] using this
  have h3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA y (renameA r (freshAlphaA B φ))) (fAllA y (renameA r φ))) :=
    ndProvA_allCongr (ctxFreshA_zero y) h3r
  exact ndProvA_iffTrans h1 (ndProvA_iffTrans h2 h3)

private theorem ndProvA_ex_alphaSwap (x y φ : PAM M) (hfy : hasFreeA y φ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA x φ) (fExA y (renameA (rSwapsA (fConsA (mPair x y) 0)) φ))) := by
  have h1 := ndProvA_all_alphaSwap x y (fNegA φ) (by simp [fNegA, hasFreeA_imp, hfy, bOrA])
  rw [renameA_neg] at h1
  exact ndProvA_negCongr h1

private theorem ndProvA_foBisimInterp_swap {x y ψ : PAM M} (hp : noPredA ψ = 1)
    (huy : usesVarA y ψ = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0)
      (fIffA ((foBisimInterp M).interpA ψ)
        ((foBisimInterp M).interpA (renameA (rSwapsA (fConsA (mPair x y) 0)) ψ))) := by
  let r := rSwapsA (fConsA (mPair x y) 0)
  have hdef : PADef1 (fun ψ₀ : PAM M ↦ noPredA ψ₀ = 1 → usesVarA y ψ₀ = 0 →
      NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0)
        (fIffA ((foBisimInterp M).interpA ψ₀)
               ((foBisimInterp M).interpA (renameA r ψ₀)))) :=
    paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
      (paDef_imp (paDef_eq (paFun_usesVarA (paFun_const y) (paFun_proj 0)) (paFun_const 0))
        (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const (fConsA (foBisimA x y) 0))
          (paFun_fIffA ((foBisimInterp M).paFun_interpA (paFun_proj 0))
            ((foBisimInterp M).paFun_interpA (paFun_renameA (paFun_const r) (paFun_proj 0))))))
  have hstep_var : ∀ a : PAM M, a ≠ y →
      NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA x y) 0) (foBisimA a (rEval r a)) := by
    intro a hay
    simp only [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    by_cases hax : a = x
    · subst hax; rw [ite_eq_left rfl]; exact ndProvA_hyp (ctxMemA_head _ 0)
    · rw [ite_eq_right hax, ite_eq_right hay]; exact ndProvA_weaken_nil _ (foBisimA_refl a)
  refine strong_ind1 hdef (fun c ih hpc huc ↦ ?_) ψ hp huy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, (foBisimInterp M).interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl _ _ _
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_eq, (foBisimInterp M).interpA_eq, (foBisimInterp M).interpA_eq]
    exact ndProvA_foBisimA_congr (hstep_var _ huc.1.symm) (hstep_var _ huc.2.symm)
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_mem, (foBisimInterp M).interpA_mem, (foBisimInterp M).interpA_mem]
    exact ndProvA_foMemQA_congr (hstep_var _ huc.1.symm) (hstep_var _ huc.2.symm)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt1 : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, usesVarA_imp, bOrA_zero_iff] at huc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rw [h, renameA_imp, (foBisimInterp M).interpA_imp, (foBisimInterp M).interpA_imp]
    exact ndProvA_impCongr (ih _ hlt1 hp1 huc.1) (ih _ hlt2 hp2 huc.2)
  · have hlt2 : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huc
    rw [h, renameA_all, (foBisimInterp M).interpA_all, (foBisimInterp M).interpA_all]
    by_cases hzx : fArg1A c = x
    · have hrev : rEval r (fArg1A c) = y := by
        simp [r, hzx, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
      rw [hrev, hzx]
      have hfy_orig : hasFreeA y (fArg2A c) = 0 := hasFreeA_eq_zero_of_usesVarA huc.2
      have hfy_interp : hasFreeA y ((foBisimInterp M).interpA (fArg2A c)) = 0 := by
        rw [(foBisimInterp M).hasFreeA_interpA (fun _ _ _ ↦ hasFreeA_foBisimA _ _ _)
              (fun _ _ _ ↦ hasFreeA_foMemQA _ _ _) y (fArg2A c)]
        exact hfy_orig
      have halp := ndProvA_all_alphaSwap x y ((foBisimInterp M).interpA (fArg2A c)) hfy_interp
      have hri := ndProvA_allCongr (ctxFreshA_zero y) (ndProvA_renameA_interpA r (fArg2A c) hpc)
      exact ndProvA_weaken_nil _ (ndProvA_iffTrans halp hri)
    · have hrev : rEval r (fArg1A c) = fArg1A c := by
        simp [r, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hzx,
          huc.1.symm]
      rw [hrev]
      refine ndProvA_allCongr ?_ (ih _ hlt2 hpc huc.2)
      rw [ctxFreshA_cons_iff]
      refine ⟨?_, ctxFreshA_zero _⟩
      simp [hasFreeA_foBisimA, bOrA, bEqA, hzx, huc.1.symm]

private theorem pam_ne_nat {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  natCast_ne_pam' h

private theorem nd_repA_bisimCongr {B' A φ1 Ψc : PAM M}
    (hB30 : (30 : PAM M) ≤ B') (hAB : B' < A)
    (hp1 : noPredA φ1 = 1) (hAφ1 : freshVarA φ1 < A) (_hAΨc : freshVarA Ψc < A)
    (hΨ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA ((foBisimInterp M).interpA φ1) Ψc))
    (hbd : hasBoundA (A + 3) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hbh : hasBoundA (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hTmpl : ∀ w : PAM M, w < B' → w ≠ A + 3 → w ≠ A + 2 →
      usesVarA w (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hr_hi : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) (A + v) = v) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (instPredA 0 (A + 3) (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc)
        (foFormulaPToA repBisimCongrP)) := by
  let I := foBisimInterp M
  let r : PAM M := rBlockSwapA B' 0 A
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  have hdB' : B' ≤ d₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 3)
  have hhB' : B' ≤ h₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 2)
  have hdh : d₀ ≠ h₀ := fun e ↦
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 3 ≠ 2) : (3 : PAM M)
      ≠ 2)
      ((add_left_inj_pam A).mp e)
  have h20 : (20 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 20 < 30))
    hB30
  have h21 : (21 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 21 < 30))
    hB30
  have h22 : (22 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 22 < 30))
    hB30
  have h23 : (23 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 23 < 30))
    hB30
  have h20_21 : (20 : PAM M) ≠ 21 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 20 ≠ 21)
  have h20_22 : (20 : PAM M) ≠ 22 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 20 ≠ 22)
  have h21_22 : (21 : PAM M) ≠ 22 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 21 ≠ 22)
  have h21_23 : (21 : PAM M) ≠ 23 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 21 ≠ 23)
  have h22_23 : (22 : PAM M) ≠ 23 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 22 ≠ 23)
  have hd20 : d₀ ≠ 20 := ne_of_gt (lt_of_lt_of_le h20 hdB')
  have hd21 : d₀ ≠ 21 := ne_of_gt (lt_of_lt_of_le h21 hdB')
  have hd22 : d₀ ≠ 22 := ne_of_gt (lt_of_lt_of_le h22 hdB')
  have hd23 : d₀ ≠ 23 := ne_of_gt (lt_of_lt_of_le h23 hdB')
  have hh20 : h₀ ≠ 20 := ne_of_gt (lt_of_lt_of_le h20 hhB')
  have hh21 : h₀ ≠ 21 := ne_of_gt (lt_of_lt_of_le h21 hhB')
  have hh22 : h₀ ≠ 22 := ne_of_gt (lt_of_lt_of_le h22 hhB')
  have hh23 : h₀ ≠ 23 := ne_of_gt (lt_of_lt_of_le h23 hhB')
  simp only [repBisimCongrP, foFormulaPToA, foFormulaPToA_iff, foFormulaPToA_toFormulaP,
    instPredA_all, instPredA_imp, instPredA_iff, instPredA_foFormulaToA, instPredA_repPred]
  simp only [foFormulaToA_foBisim, Nat.cast_ofNat]
  refine ndProvA_allI (ctxFreshA_zero _) (ndProvA_allI (ctxFreshA_zero _)
    (ndProvA_allI (ctxFreshA_zero _) (ndProvA_allI (ctxFreshA_zero _)
      (ndProvA_impI (ndProvA_impI ?_)))))
  let φr : PAM M := renameA r φ1
  have hpφr : noPredA φr = 1 := noPredA_renameA hp1
  have htmpl_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA tmpl (I.interpA φr)) := by
    have h1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA tmpl (renameA r (I.interpA φ1))) := by
      have := ndProvA_rename_cgb2NoPred r 0 _ (ndProvA_iffSym hΨ_iff)
      simpa only [ctxMapRenameA_zero, renameA_iff] using this
    exact ndProvA_iffTrans h1 (ndProvA_renameA_interpA r φ1 hp1)
  have hφr_lt : ∀ w : PAM M, w < B' → usesVarA w φr = 0 := fun w hw ↦ by
    have : w = rEval r (A + w) := (hr_hi w hw).symm
    rw [this, usesVarA_renameA]
    exact usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAφ1) (le_add_right_pam A w))
  have hpair_iff : ∀ u v : PAM M, u < B' → v < B' → u ≠ v →
      NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (subst2A d₀ h₀ u v tmpl)
          (I.interpA (renameA (rSwapsA (fConsA (mPair d₀ u) (fConsA (mPair h₀ v) 0))) φr))) := by
    intro u v hu hv huv
    let ruv := rSwapsA (fConsA (mPair d₀ u) (fConsA (mPair h₀ v) 0))
    have hdu : d₀ ≠ u := ne_of_gt (lt_of_lt_of_le hu hdB')
    have hdv : d₀ ≠ v := ne_of_gt (lt_of_lt_of_le hv hdB')
    have hhu : h₀ ≠ u := ne_of_gt (lt_of_lt_of_le hu hhB')
    have hhv : h₀ ≠ v := ne_of_gt (lt_of_lt_of_le hv hhB')
    have huu : usesVarA u tmpl = 0 := hTmpl u hu hdu.symm hhu.symm
    have huv' : usesVarA v tmpl = 0 := hTmpl v hv hdv.symm hhv.symm
    rw [subst2A_eq_renameA_swap2 hdh hdu hdv hhu hhv huv hbd hbh huu huv']
    have h1 :
      NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (renameA ruv tmpl) (renameA ruv (I.interpA φr))) :=
      by
      have := ndProvA_rename_cgb2NoPred ruv 0 _ htmpl_iff
      simpa only [ctxMapRenameA_zero, renameA_iff] using this
    exact ndProvA_iffTrans h1 (ndProvA_renameA_interpA ruv φr hpφr)
  let r20_22 := rSwapsA (fConsA (mPair d₀ 20) (fConsA (mPair h₀ 22) 0))
  let r21_22 := rSwapsA (fConsA (mPair d₀ 21) (fConsA (mPair h₀ 22) 0))
  let r21_23 := rSwapsA (fConsA (mPair d₀ 21) (fConsA (mPair h₀ 23) 0))
  have h_a : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (subst2A d₀ h₀ 20 22 tmpl) (I.interpA (renameA r20_22 φr))) :=
    hpair_iff 20 22 h20 h22 h20_22
  have h_c : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (subst2A d₀ h₀ 21 23 tmpl) (I.interpA (renameA r21_23 φr))) :=
    hpair_iff 21 23 h21 h23 h21_23
  have hu21 : usesVarA 21 (renameA r20_22 φr) = 0 := by
    have : (21 : PAM M) = rEval r20_22 21 := by
      simp [r20_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hd21.symm, hh21.symm, h20_21.symm, h21_22]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hφr_lt 21 h21
  have hcomp1 : renameA (rSwapsA (fConsA (mPair 20 21) 0)) (renameA r20_22 φr) =
    renameA r21_22 φr := by
    refine renameA_comp fun v hv ↦ ?_
    have hv20 : v ≠ 20 := fun h' ↦ hv (h' ▸ hφr_lt 20 h20)
    have hv21 : v ≠ 21 := fun h' ↦ hv (h' ▸ hφr_lt 21 h21)
    have hv22 : v ≠ 22 := fun h' ↦ hv (h' ▸ hφr_lt 22 h22)
    simp only [r20_22, r21_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hvd : v = d₀
    · subst hvd; simp [hdh, hd22]
    · by_cases hvh : v = h₀
      · subst hvh; simp [hd22.symm, h20_22.symm, h21_22.symm]
      · simp [hvd, hvh, hv20, hv21, hv22]
  have hstep1 :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA 22 23) (fConsA (foBisimA 20 21) 0))
      (fIffA (I.interpA (renameA r20_22 φr)) (I.interpA (renameA r21_22 φr))) := by
    have hs :=
      ndProvA_foBisimInterp_swap (x := 20) (y := 21) (ψ := renameA r20_22 φr)
      (noPredA_renameA hpφr) hu21
    rw [hcomp1] at hs
    exact ndProvA_weaken1 hs
  have hu23 : usesVarA 23 (renameA r21_22 φr) = 0 := by
    have : (23 : PAM M) = rEval r21_22 23 := by
      simp [r21_22, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hd23.symm, hh23.symm, h21_23.symm, h22_23.symm]
    conv_lhs => rw [this]
    rw [usesVarA_renameA]; exact hφr_lt 23 h23
  have hcomp2 : renameA (rSwapsA (fConsA (mPair 22 23) 0)) (renameA r21_22 φr) =
    renameA r21_23 φr := by
    refine renameA_comp fun v hv ↦ ?_
    have hv21 : v ≠ 21 := fun h' ↦ hv (h' ▸ hφr_lt 21 h21)
    have hv22 : v ≠ 22 := fun h' ↦ hv (h' ▸ hφr_lt 22 h22)
    have hv23 : v ≠ 23 := fun h' ↦ hv (h' ▸ hφr_lt 23 h23)
    simp only [r21_22, r21_23, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hvd : v = d₀
    · subst hvd; simp [hdh, hd22, hd23, h21_22, h21_23]
    · by_cases hvh : v = h₀
      · subst hvh; simp [hd22.symm, hd23.symm, h21_22.symm, h21_23.symm]
      · simp [hvd, hvh, hv21, hv22, hv23]
  have hstep2 :
    NDProvA (CGB2AxNoPredA (M := M)) (fConsA (foBisimA 22 23) (fConsA (foBisimA 20 21) 0))
      (fIffA (I.interpA (renameA r21_22 φr)) (I.interpA (renameA r21_23 φr))) := by
    have hs :=
      ndProvA_foBisimInterp_swap (x := 22) (y := 23) (ψ := renameA r21_22 φr)
      (noPredA_renameA hpφr) hu23
    rw [hcomp2] at hs
    exact ndProvA_weaken (fun χ hχ ↦ by
      rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | h0
      · exact ctxMemA_head _ _
      · rw [ctxMemA_zero_iff] at h0; exact False.elim h0) hs
  exact ndProvA_iffTrans (ndProvA_weaken_nil _ h_a)
    (ndProvA_iffTrans hstep1 (ndProvA_iffTrans hstep2 (ndProvA_weaken_nil _ (ndProvA_iffSym h_c))))

private theorem nd_repA_step4_5a {B' A Ψc : PAM M}
    (hB30 : (30 : PAM M) ≤ B') (hAB : B' < A) (hAΨc : freshVarA Ψc < A)
    (hAbis21 : freshVarA (foBisimA (M := M) 2 1) < A)
    (hAmem21 : freshVarA (foMemQA (M := M) 2 1) < A)
    (hAmem30 : freshVarA (foMemQA (M := M) 3 0) < A)
    (hb0c : hasBoundA 0 Ψc = 0) (hb2c : hasBoundA 2 Ψc = 0) (hb3c : hasBoundA 3 Ψc = 0)
    (hbd : hasBoundA (A + 3) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hbh : hasBoundA (A + 2) (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hTmpl : ∀ w : PAM M, w < B' → w ≠ A + 3 → w ≠ A + 2 →
      usesVarA w (renameA (rBlockSwapA B' 0 A) Ψc) = 0)
    (hr_lt : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) v = A + v)
    (hr_hi : ∀ v : PAM M, v < B' → rEval (rBlockSwapA B' 0 A) (A + v) = v)
    (hP1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA (subst2A (A + 3) (A +
          2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)) (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) (subst2A (A + 3) (A +
            2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)))))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) (subst2A (A + 3) (A +
            2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)))) (foMemQA 2 1))))))) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA (A + 3) (fExA (A + 1) (fAllA (A + 2)
          (fImpA (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)
            (foBisimA (A + 2) (A + 1))))))
        (fExA (A + 1) (fAllA (A + 2) (fAndA
          (fImpA (foMemQA (A + 2) (A + 1)) (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc))))
          (fImpA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)))
            (foMemQA (A + 2) (A + 1))))))) := by
  let r : PAM M := rBlockSwapA B' 0 A
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  let Ψs : PAM M := subst2A d₀ h₀ 3 2 tmpl
  have h0B : (0 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 30))
    hB30
  have h1B : (1 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 30))
    hB30
  have h2B : (2 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 30))
    hB30
  have h3B : (3 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 3 < 30))
    hB30
  have h01 : (0 : PAM M) ≠ 1 := zero_ne_one_pam
  have h02 : (0 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 2)
  have h03 : (0 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1 : A ≠ 1 := ne_of_gt (lt_trans h1B hAB)
  have hA2 : A ≠ 2 := ne_of_gt (lt_trans h2B hAB)
  have hA3 : A ≠ 3 := ne_of_gt (lt_trans h3B hAB)
  have hd0 : d₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_trans h0B hAB) (le_add_right_pam A 3))
  have hh0 : h₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_trans h0B hAB) (le_add_right_pam A 2))
  have hd2 : d₀ ≠ 2 := ne_of_gt (lt_of_lt_of_le (lt_trans h2B hAB) (le_add_right_pam A 3))
  have hh2 : h₀ ≠ 2 := ne_of_gt (lt_of_lt_of_le (lt_trans h2B hAB) (le_add_right_pam A 2))
  have hd3 : d₀ ≠ 3 := ne_of_gt (lt_of_lt_of_le (lt_trans h3B hAB) (le_add_right_pam A 3))
  have hh3 : h₀ ≠ 3 := ne_of_gt (lt_of_lt_of_le (lt_trans h3B hAB) (le_add_right_pam A 2))
  have hdh : d₀ ≠ h₀ := fun e ↦ h23.symm ((add_left_inj_pam A).mp e)
  have hu0_Ψs : usesVarA 0 Ψs = 0 :=
    usesVarA_subst2A_zero hd0.symm hh0.symm h03 h02 (hTmpl 0 h0B hd0.symm hh0.symm)
  have hhb_0_Ψs : hasBoundA 0 Ψs = 0 := hasBoundA_eq_zero_of_usesVarA hu0_Ψs
  have hhb_A_Ψs : hasBoundA A Ψs = 0 := by
    rw [hasBoundA_subst2A_eq]
    have : A = rEval r 0 := by simpa only [add_zero] using (hr_lt 0 h0B).symm
    rw [this, hasBoundA_renameA]; exact hb0c
  have hhb_0_bis21 : hasBoundA 0 (foBisimA (M := M) 2 1) = 0 :=
    hasBoundA_foBisimA_of_le (zero_le_pam _)
  have hhb_0_mem21 : hasBoundA 0 (foMemQA (M := M) 2 1) = 0 :=
    hasBoundA_foMemQA_of_le (zero_le_pam _)
  have hhb_0_mem30 : hasBoundA 0 (foMemQA (M := M) 3 0) = 0 :=
    hasBoundA_foMemQA_of_le (zero_le_pam _)
  have hhb_A_bis21 : hasBoundA A (foBisimA (M := M) 2 1) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAbis21))
  have hhb_A_mem21 : hasBoundA A (foMemQA (M := M) 2 1) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAmem21))
  have hhb_A_mem30 : hasBoundA A (foMemQA (M := M) 3 0) = 0 :=
    hasBoundA_eq_zero_of_usesVarA (usesVarA_eq_zero_of_ge (le_of_lt hAmem30))
  have hhb_0_tmpl : hasBoundA 0 (renameA (rBlockSwapA B' 0 A) Ψc) = 0 :=
    (hasBoundA_subst2A_eq 0 d₀ h₀ 3 2 tmpl).symm.trans hhb_0_Ψs
  have hhb_A_tmpl : hasBoundA A (renameA (rBlockSwapA B' 0 A) Ψc) = 0 :=
    (hasBoundA_subst2A_eq A d₀ h₀ 3 2 tmpl).symm.trans hhb_A_Ψs
  have hP1_sub := ndProvA_allE (x := 0) (y := A)
    (by simp [hasBoundA_imp, hasBoundA_all, hasBoundA_ex, hasBoundA_and,
          bOrA, bEqA, hhb_0_tmpl, hhb_0_bis21, hhb_0_mem21, hhb_0_mem30, h01, h02, h03])
    (by simp [hasBoundA_imp, hasBoundA_all, hasBoundA_ex, hasBoundA_and,
          bOrA, bEqA, hhb_A_tmpl, hhb_A_bis21, hhb_A_mem21, hhb_A_mem30, hA1, hA2, hA3])
    (ndProvA_allI (ctxFreshA_zero 0) hP1)
  have hsub0_Ψs : substA 0 A (subst2A (A + 3) (A + 2) 3 2 (renameA (rBlockSwapA B' 0 A) Ψc)) = Ψs :=
    substA_noop (hasFreeA_eq_zero_of_usesVarA hu0_Ψs)
  have hsub0_bis21 : substA 0 A (foBisimA (M := M) 2 1) = foBisimA 2 1 :=
    substA_noop (by simp [hasFreeA_foBisimA, bOrA, bEqA, h02, h01])
  have hsub0_mem21 : substA 0 A (foMemQA (M := M) 2 1) = foMemQA 2 1 :=
    substA_noop (by simp [hasFreeA_foMemQA, bOrA, bEqA, h02, h01])
  simp only [substA_imp, substA_all, substA_ex_ite, substA_and,
    ite_eq_right h03.symm, ite_eq_right h01.symm, ite_eq_right h02.symm,
    hsub0_Ψs, hsub0_bis21, hsub0_mem21] at hP1_sub
  have hsub0_mem30 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (substA 0 A (foMemQA 3 0)) (foMemQA 3 A)) := by
    simpa only [ite_eq_right h03.symm, ↓reduceIte] using
      ndProvA_substA_foMemQA (CGB2AxNoPredA (M := M)) 0 A 3 0 hAmem30
  have hP2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψs (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 A) Ψs)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 A) Ψs)) (foMemQA 2 1)))))) := by
    have hRhs := ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr hsub0_mem30 (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 Ψs))
    have hCon := ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr
        (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)) hRhs)
        (ndProvA_impCongr hRhs (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)))))
    exact ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr
      (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψs (foBisimA 2 1)))))) hCon))
      hP1_sub
  have hP3_raw := ndProvA_rename_cgb2NoPred r 0 _ hP2
  rw [ctxMapRenameA_zero] at hP3_raw
  have hr1 : rEval r 1 = A + 1 := hr_lt 1 h1B
  have hr2 : rEval r 2 = A + 2 := hr_lt 2 h2B
  have hr3 : rEval r 3 = A + 3 := hr_lt 3 h3B
  have hrA : rEval r A = 0 := by simpa only [add_zero] using hr_hi 0 h0B
  have hrA2 : rEval r (A + 2) = 2 := hr_hi 2 h2B
  have hrA3 : rEval r (A + 3) = 3 := hr_hi 3 h3B
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let Ψ32 : PAM M := renameA r32 Ψc
  have hrΨs : renameA r Ψs = Ψ32 := by
    have hb3t : hasBoundA 3 tmpl = 0 :=
      hasBoundA_eq_zero_of_usesVarA (hTmpl 3 h3B hd3.symm hh3.symm)
    have hb2t : hasBoundA 2 tmpl = 0 :=
      hasBoundA_eq_zero_of_usesVarA (hTmpl 2 h2B hd2.symm hh2.symm)
    rw [show Ψs = subst2A d₀ h₀ 3 2 tmpl from rfl,
      renameA_subst2A r d₀ h₀ 3 2 tmpl hdh hbd hbh hb3t hb2t]
    dsimp only [d₀, h₀, tmpl]
    rw [hrA3, hrA2, hr3, hr2, renameA_rBlockSwapA_invol]
    exact subst2A_eq_renameA_swap2 h23.symm hd3.symm hh3.symm hd2.symm hh2.symm hdh hb3c hb2c
      (usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3)))
      (usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2)))
  simp only [renameA_imp, renameA_all, renameA_ex, renameA_and, hr1, hr2, hr3, hrΨs] at hP3_raw
  have hren_bis : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foBisimA 2 1)) (foBisimA (A + 2) (A + 1))) := by
    simpa only [hr2, hr1] using ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) r 2 1
  have hren_mem21 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foMemQA 2 1)) (foMemQA (A + 2) (A + 1))) := by
    simpa only [hr2, hr1] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) r 2 1
  have hren_mem3A : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (renameA r (foMemQA 3 A)) (foMemQA (A + 3) 0)) := by
    simpa only [hr3, hrA] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) r 3 A
  have hL := ndProvA_allCongr (ctxFreshA_zero (A + 3)) (ndProvA_exCongr (ctxFreshA_zero (A + 1))
    (ndProvA_allCongr (ctxFreshA_zero (A +
      2)) (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ32) hren_bis)))
  have hRhs :=
    ndProvA_exCongr (ctxFreshA_zero (A + 3)) (ndProvA_andCongr hren_mem3A (ndProvA_iffRefl _ 0 Ψ32))
  have hR := ndProvA_exCongr (ctxFreshA_zero (A + 1)) (ndProvA_allCongr (ctxFreshA_zero (A + 2))
    (ndProvA_andCongr (ndProvA_impCongr hren_mem21 hRhs) (ndProvA_impCongr hRhs hren_mem21)))
  exact ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr hL hR)) hP3_raw

private theorem nd_repA_step5b_ant {A Ψc : PAM M} (h3A : (3 : PAM M) < A)
    (hAΨc : freshVarA Ψc < A) (hΨc_f1 : hasFreeA 1 Ψc = 0) (hΨc_u1 : usesVarA 1 Ψc = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fAllA (A + 3) (fExA (A + 1) (fAllA (A + 2)
          (fImpA (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)
            (foBisimA (A + 2) (A + 1))))))
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))) := by
  have h1A : (1 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3)) h3A
  have h2A : (2 : PAM M) < A :=
    lt_trans (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3)) h3A
  have h12 : (1 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 2)
  have h13 : (1 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1_1 : A + 1 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 1))
  have hA1_2 : A + 1 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 1))
  have hA1_3 : A + 1 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 1))
  have hA2_2 : A + 2 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 2))
  have hA2_3 : A + 2 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 2))
  have hA3_1 : A + 3 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 3))
  have hA3_2 : A + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 3))
  have hA3_3 : A + 3 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 3))
  have hA1_A2 : A + 1 ≠ A + 2 := fun e ↦ h12 ((add_left_inj_pam A).mp e)
  have hA1_A3 : A + 1 ≠ A + 3 := fun e ↦ h13 ((add_left_inj_pam A).mp e)
  have hA2_A3 : A + 2 ≠ A + 3 := fun e ↦ h23 ((add_left_inj_pam A).mp e)
  have huA1 : usesVarA (A + 1) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 1))
  have huA2 : usesVarA (A + 2) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2))
  have huA3 : usesVarA (A + 3) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3))
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let sw3 : PAM M := rSwapsA (fConsA (mPair (A + 3) 3) 0)
  let sw2 : PAM M := rSwapsA (fConsA (mPair (A + 2) 2) 0)
  let sw1 : PAM M := rSwapsA (fConsA (mPair (A + 1) 1) 0)
  let Ψ32 : PAM M := renameA r32 Ψc
  let Ψ3 : PAM M := renameA sw3 Ψc
  have hsw2_Ψ32 : renameA sw2 Ψ32 = Ψ3 := by
    refine renameA_comp fun v hv ↦ ?_
    have hvA3 : v ≠ A + 3 := fun h' ↦ hv (h' ▸ huA3)
    have hvA2 : v ≠ A + 2 := fun h' ↦ hv (h' ▸ huA2)
    simp only [sw2, sw3, r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hv3 : v = 3
    · subst hv3; simp [h23.symm, hA2_3.symm, hA3_3.symm, hA2_A3.symm, hA3_2]
    · by_cases hv2 : v = 2
      · subst hv2; simp [hv3, hA3_2.symm, hA2_A3, hA2_3]
      · simp [hv3, hv2, hvA3, hvA2]
  have hsw1_Ψ3 : renameA sw1 Ψ3 = Ψ3 := by
    conv_rhs => rw [← renameA_zero Ψ3]
    refine renameA_ext fun v hv ↦ ?_
    have hv1 : v ≠ 1 := by
      intro h'; subst h'
      have : (1 : PAM M) = rEval sw3 1 := by
        simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
          hA3_1.symm, h13]
      rw [this, usesVarA_renameA] at hv; exact hv hΨc_u1
    have hvA1 : v ≠ A + 1 := by
      intro h'; subst h'
      have : A + 1 = rEval sw3 (A + 1) := by
        simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
          hA1_A3, hA1_3]
      rw [this, usesVarA_renameA] at hv; exact hv huA1
    simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hv1,
      hvA1, rEval_zero]
  have hsw3_Ψ3 : renameA sw3 Ψ3 = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_comp fun v _ ↦ ?_
    simp only [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      rEval_zero]
    by_cases h1 : v = A + 3
    · subst h1; simp [hA3_3.symm]
    · by_cases h2 : v = 3
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hf2_Ψ32 : hasFreeA 2 Ψ32 = 0 := by
    have : (2 : PAM M) = rEval r32 (A + 2) := by
      simp [r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hA2_2,
        h23, hA3_2.symm]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA2
  have hf1_Ψ3 : hasFreeA 1 Ψ3 = 0 := by
    have : (1 : PAM M) = rEval sw3 1 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_1.symm, h13]
    rw [this, hasFreeA_renameA]; exact hΨc_f1
  have hf3_Ψ3 : hasFreeA 3 Ψ3 = 0 := by
    have : (3 : PAM M) = rEval sw3 (A + 3) := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA3
  have ha1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 2) (fImpA Ψ32 (foBisimA (A + 2) (A + 1))))
             (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1))))) := by
    have hs := ndProvA_all_alphaSwap (A + 2) 2 (fImpA Ψ32 (foBisimA (A + 2) (A + 1))) (by
      simp [hasFreeA_imp, hasFreeA_foBisimA, hf2_Ψ32, bOrA, bEqA, hA2_2.symm, hA1_2.symm])
    rw [renameA_imp, hsw2_Ψ32] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foBisimA (A + 2) (A + 1))) (foBisimA 2 (A + 1))) := by
      have h := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw2 (A + 2) (A + 1)
      simpa only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA1_A2, hA1_2] using h
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ3) hb))
  have ha2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 1) (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1)))))
             (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1))))) := by
    have hs := ndProvA_ex_alphaSwap (A + 1) 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 (A + 1)))) (by
      simp [hasFreeA_all, hasFreeA_imp, hasFreeA_foBisimA, hf1_Ψ3, bAndA, bNotA, bOrA, bEqA,
        h12, hA1_1.symm])
    have h2ev : rEval sw1 2 = 2 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_2.symm, h12.symm]
    rw [renameA_all, h2ev, renameA_imp, hsw1_Ψ3] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foBisimA 2 (A + 1))) (foBisimA 2 1)) := by
      have h := ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw1 2 (A + 1)
      simpa only [h2ev, sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
        swap1A, ↓reduceIte] using h
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2) (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψ3) hb)))
  have ha3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 3) (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1)))))
             (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))) := by
    have hs := ndProvA_all_alphaSwap (A + 3) 3 (fExA 1 (fAllA 2 (fImpA Ψ3 (foBisimA 2 1)))) (by
      simp [hasFreeA_ex, hasFreeA_all, hasFreeA_imp, hasFreeA_foBisimA, hf3_Ψ3, bAndA, bNotA,
        bOrA, bEqA, h13.symm, h23.symm])
    have h1ev : rEval sw3 1 = 1 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_1.symm, h13]
    have h2ev : rEval sw3 2 = 2 := by
      simp [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA3_2.symm, h23]
    rw [renameA_ex, h1ev, renameA_all, h2ev, renameA_imp, hsw3_Ψ3] at hs
    have hb : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw3 (foBisimA 2 1)) (foBisimA 2 1)) := by
      simpa only [h2ev, h1ev] using ndProvA_foBisimA_rename (CGB2AxNoPredA (M := M)) sw3 2 1
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 3)
      (ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_impCongr (ndProvA_iffRefl _ 0 Ψc) hb))))
  exact ndProvA_iffTrans (ndProvA_allCongr (ctxFreshA_zero (A + 3))
    (ndProvA_iffTrans (ndProvA_exCongr (ctxFreshA_zero (A + 1)) ha1) ha2)) ha3

private theorem nd_repA_step5b_con {A Ψc : PAM M} (h3A : (3 : PAM M) < A)
    (hAΨc : freshVarA Ψc < A) (hΨc_f1 : hasFreeA 1 Ψc = 0) (hΨc_u1 : usesVarA 1 Ψc = 0) :
    NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fExA (A + 1) (fAllA (A + 2) (fAndA
          (fImpA (foMemQA (A + 2) (A + 1)) (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc))))
          (fImpA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0)
            (renameA (rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))) Ψc)))
            (foMemQA (A + 2) (A + 1))))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1)))))) := by
  have h0A : (0 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 3)) h3A
  have h1A : (1 : PAM M) < A :=
    lt_trans
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 3)) h3A
  have h2A : (2 : PAM M) < A :=
    lt_trans (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 3)) h3A
  have h01 : (0 : PAM M) ≠ 1 := zero_ne_one_pam
  have h02 : (0 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 2)
  have h03 : (0 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 0 ≠ 3)
  have h12 : (1 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 2)
  have h13 : (1 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 1 ≠ 3)
  have h23 : (2 : PAM M) ≠ 3 := by
    simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 2 ≠ 3)
  have hA1_0 : A + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 1))
  have hA1_1 : A + 1 ≠ 1 := ne_of_gt (lt_of_lt_of_le h1A (le_add_right_pam A 1))
  have hA1_2 : A + 1 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 1))
  have hA1_3 : A + 1 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 1))
  have hA2_0 : A + 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 2))
  have hA2_2 : A + 2 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 2))
  have hA2_3 : A + 2 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 2))
  have hA3_0 : A + 3 ≠ 0 := ne_of_gt (lt_of_lt_of_le h0A (le_add_right_pam A 3))
  have hA3_2 : A + 3 ≠ 2 := ne_of_gt (lt_of_lt_of_le h2A (le_add_right_pam A 3))
  have hA3_3 : A + 3 ≠ 3 := ne_of_gt (lt_of_lt_of_le h3A (le_add_right_pam A 3))
  have hA1_A2 : A + 1 ≠ A + 2 := fun e ↦ h12 ((add_left_inj_pam A).mp e)
  have hA2_A3 : A + 2 ≠ A + 3 := fun e ↦ h23 ((add_left_inj_pam A).mp e)
  have huA1 : usesVarA (A + 1) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 1))
  have huA2 : usesVarA (A + 2) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 2))
  have huA3 : usesVarA (A + 3) Ψc = 0 :=
    usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A 3))
  let r32 : PAM M := rSwapsA (fConsA (mPair 3 (A + 3)) (fConsA (mPair 2 (A + 2)) 0))
  let sw3 : PAM M := rSwapsA (fConsA (mPair (A + 3) 3) 0)
  let sw2 : PAM M := rSwapsA (fConsA (mPair (A + 2) 2) 0)
  let sw1 : PAM M := rSwapsA (fConsA (mPair (A + 1) 1) 0)
  let Ψ32 : PAM M := renameA r32 Ψc
  let Ψ2 : PAM M := renameA sw2 Ψc
  have hsw3_Ψ32 : renameA sw3 Ψ32 = Ψ2 := by
    refine renameA_comp fun v hv ↦ ?_
    have hvA3 : v ≠ A + 3 := fun h' ↦ hv (h' ▸ huA3)
    have hvA2 : v ≠ A + 2 := fun h' ↦ hv (h' ▸ huA2)
    simp only [sw2, sw3, r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
      swap1A]
    by_cases hv3 : v = 3
    · subst hv3; simp [h23.symm, hA2_3.symm]
    · by_cases hv2 : v = 2
      · subst hv2; simp [hA2_A3, hA2_2.symm, hA2_3]
      · simp [hv3, hv2, hvA3, hvA2]
  have hsw2_Ψ2 : renameA sw2 Ψ2 = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_comp fun v _ ↦ ?_
    simp only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
      rEval_zero]
    by_cases h1 : v = A + 2
    · subst h1; simp [hA2_2.symm]
    · by_cases h2 : v = 2
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hsw1_Ψc : renameA sw1 Ψc = Ψc := by
    conv_rhs => rw [← renameA_zero Ψc]
    refine renameA_ext fun v hv ↦ ?_
    have hv1 : v ≠ 1 := fun h' ↦ hv (h' ▸ hΨc_u1)
    have hvA1 : v ≠ A + 1 := fun h' ↦ hv (h' ▸ huA1)
    simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hv1,
      hvA1, rEval_zero]
  have hf3_Ψ32 : hasFreeA 3 Ψ32 = 0 := by
    have : (3 : PAM M) = rEval r32 (A + 3) := by
      simp [r32, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A, hA3_2,
        hA2_A3.symm, hA3_3]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA3
  have hf2_Ψ2 : hasFreeA 2 Ψ2 = 0 := by
    have : (2 : PAM M) = rEval sw2 (A + 2) := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A]
    rw [this, hasFreeA_renameA]; exact hasFreeA_eq_zero_of_usesVarA huA2
  have hc1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 3) (fAndA (foMemQA (A + 3) 0) Ψ32))
             (fExA 3 (fAndA (foMemQA 3 0) Ψ2))) := by
    have hs := ndProvA_ex_alphaSwap (A + 3) 3 (fAndA (foMemQA (A + 3) 0) Ψ32) (by
      simp [hasFreeA_and, hasFreeA_foMemQA, hf3_Ψ32, bOrA, bEqA, hA3_3.symm, h03.symm])
    rw [renameA_and, hsw3_Ψ32] at hs
    have hm : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw3 (foMemQA (A + 3) 0)) (foMemQA 3 0)) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw3 (A + 3) 0
      simpa only [sw3, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA3_0.symm, h03] using h
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr hm (ndProvA_iffRefl _ 0 Ψ2)))
  have hc2 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAllA (A + 2) (fAndA
                (fImpA (foMemQA (A + 2) (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψ2)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ2)) (foMemQA (A + 2) (A + 1)))))
             (fAllA 2 (fAndA
                (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1)))))) := by
    have hs := ndProvA_all_alphaSwap (A + 2) 2
      (fAndA (fImpA (foMemQA (A + 2) (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψ2)))
             (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ2)) (foMemQA (A + 2) (A + 1)))) (by
        simp [hasFreeA_and, hasFreeA_imp, hasFreeA_ex, hasFreeA_foMemQA, hf2_Ψ2,
          bAndA, bNotA, bOrA, bEqA, hA2_2.symm, hA1_2.symm, h23, h02.symm])
    have h3ev : rEval sw2 3 = 3 := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA2_3.symm, h23.symm]
    have h0ev : rEval sw2 0 = 0 := by
      simp [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA2_0.symm, h02]
    rw [renameA_and, renameA_imp, renameA_imp, renameA_ex, h3ev, renameA_and, hsw2_Ψ2] at hs
    have hm1 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foMemQA (A + 2) (A + 1))) (foMemQA 2 (A + 1))) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw2 (A + 2) (A + 1)
      simpa only [sw2, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        ↓reduceIte, hA1_A2, hA1_2] using h
    have hm2 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw2 (foMemQA 3 0)) (foMemQA 3 0)) := by
      simpa only [h3ev, h0ev] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw2 3 0
    have hEx2 := ndProvA_exCongr (ctxFreshA_zero 3) (ndProvA_andCongr hm2 (ndProvA_iffRefl _ 0 Ψc))
    exact ndProvA_iffTrans hs (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr (ndProvA_impCongr hm1 hEx2) (ndProvA_impCongr hEx2 hm1)))
  have hc3 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fExA (A + 1) (fAllA 2 (fAndA
                (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1))))))
             (fExA 1 (fAllA 2 (fAndA
                (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1)))))) := by
    have hs := ndProvA_ex_alphaSwap (A + 1) 1
      (fAllA 2 (fAndA (fImpA (foMemQA 2 (A + 1)) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
                      (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 (A + 1))))) (by
        simp [hasFreeA_all, hasFreeA_and, hasFreeA_imp, hasFreeA_ex, hasFreeA_foMemQA, hΨc_f1,
          bAndA, bNotA, bOrA, bEqA, h12, hA1_1.symm, h13, h01.symm])
    have h2ev : rEval sw1 2 = 2 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_2.symm, h12.symm]
    have h3ev : rEval sw1 3 = 3 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_3.symm, h13.symm]
    have h0ev : rEval sw1 0 = 0 := by
      simp [sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair, swap1A,
        hA1_0.symm, h01]
    rw [renameA_all, h2ev, renameA_and, renameA_imp, renameA_imp, renameA_ex, h3ev,
      renameA_and, hsw1_Ψc] at hs
    have hm1 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foMemQA 2 (A + 1))) (foMemQA 2 1)) := by
      have h := ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw1 2 (A + 1)
      simpa only [h2ev, sw1, rEval_rSwapsA, swapListEval_cons, swapListEval_zero, mUnpair_mPair,
        swap1A, ↓reduceIte] using h
    have hm2 : NDProvA (CGB2AxNoPredA (M := M)) 0
        (fIffA (renameA sw1 (foMemQA 3 0)) (foMemQA 3 0)) := by
      simpa only [h3ev, h0ev] using ndProvA_foMemQA_rename (CGB2AxNoPredA (M := M)) sw1 3 0
    have hEx3 := ndProvA_exCongr (ctxFreshA_zero 3) (ndProvA_andCongr hm2 (ndProvA_iffRefl _ 0 Ψc))
    exact ndProvA_iffTrans hs (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_andCongr (ndProvA_impCongr hm1 hEx3) (ndProvA_impCongr hEx3 hm1))))
  have hStep1 := ndProvA_exCongr (ctxFreshA_zero (A + 1)) (ndProvA_allCongr (ctxFreshA_zero (A + 2))
    (ndProvA_andCongr (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA (A +
      2) (A + 1))) hc1)
      (ndProvA_impCongr hc1 (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA (A + 2) (A +
        1))))))
  exact ndProvA_iffTrans hStep1 (ndProvA_iffTrans (ndProvA_exCongr (ctxFreshA_zero (A +
    1)) hc2) hc3)

/-- **Internal Replacement under `(foBisimA, foMemQA)`**: for every predicate-free `φ : PAM M`. -/
theorem nd_repA (φ : PAM M) (hp : noPredA φ = 1) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 ((foBisimInterp M).interpA (foAxRepA φ)) := by
  rcases nd_rep_core_P_nonempty with ⟨d_core⟩
  let I := foBisimInterp M
  let B : ℕ := max d_core.varBound 30
  have hdB : d_core.varBound ≤ B := le_max_left _ _
  have hB30_nat : 30 ≤ B := le_max_right _ _
  let B' : PAM M := (B : PAM M)
  have hB30 : (30 : PAM M) ≤ B' := by simpa only [Nat.cast_ofNat] using natCast_le_iff.mpr hB30_nat
  let φ1 : PAM M := fAllA 1 φ
  have hp1 : noPredA φ1 = 1 := by simp [φ1, noPredA_all, hp]
  let Ψ₀ : PAM M := I.interpA φ1
  have hpΨ₀ : noPredA Ψ₀ = 1 := noPredA_foBisimInterp_interpA φ1 hp1
  let F : PAM M := max B' (freshVarA Ψ₀) + 1
  have hFB : B' < F := lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)
  have hFΨ₀ : freshVarA Ψ₀ ≤ F := le_trans (le_max_right _ _) (le_of_lt (lt_succ_self_pam _))
  let Ψc : PAM M := freshAlphaA F Ψ₀
  have hpΨc : noPredA Ψc = 1 := noPredA_freshAlphaA hpΨ₀
  have hΨ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA Ψ₀ Ψc) :=
    ndProvA_freshAlpha paDef_cgb2AxNoPredA 0 F Ψ₀ hFΨ₀
  have hΨc_b : ∀ v : PAM M, v < F → hasBoundA v Ψc = 0 := fun _ hv ↦ hasBoundA_freshAlphaA_lt hv
  have hΨc_f1 : hasFreeA 1 Ψc = 0 := by
    rw [hasFreeA_freshAlphaA hFΨ₀]
    simp [Ψ₀, φ1, I.interpA_all, hasFreeA_all, bEqA, bNotA, bAndA]
  let A₀ : PAM M := max (freshVarA (foBisimA (M := M) 2 1))
    (max (freshVarA (foMemQA (M := M) 2 1)) (freshVarA (foMemQA (M := M) 3 0)))
  let A : PAM M := max (max (max F (freshVarA φ1)) (freshVarA Ψc)) A₀ + 1
  have hAF : F < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hAB : B' < A := lt_trans hFB hAF
  have hAφ1 : freshVarA φ1 < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    (lt_succ_self_pam _)
  have hAΨc : freshVarA Ψc < A :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)
  have hAbis21 : freshVarA (foBisimA (M := M) 2 1) < A :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)
  have hAmem21 : freshVarA (foMemQA (M := M) 2 1) < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (lt_succ_self_pam _)
  have hAmem30 : freshVarA (foMemQA (M := M) 3 0) < A :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (lt_succ_self_pam _)
  let r : PAM M := rBlockSwapA B' 0 A
  have hr_lt : ∀ v : PAM M, v < B' → rEval r v = A + v := fun v hv ↦ by
    rw [rEval_rBlockSwapA, blockSwapA, ite_eq_left (by simpa only [zero_add] using le_of_lt hAB),
      ite_eq_left ⟨zero_le_pam v, by simpa only [zero_add] using hv⟩]
    have hv0 : v - 0 = v := by simpa only [add_zero] using add_sub_cancel_right_pam v 0
    rw [hv0]
  have hr_hi : ∀ v : PAM M, v < B' → rEval r (A + v) = v := fun v hv ↦ by
    have hlt := hr_lt v hv
    have hinv : rEval r (rEval r v) = v := by
      rw [rEval_rBlockSwapA, rEval_rBlockSwapA, blockSwapA_invol]
    rw [← hlt, hinv]
  have h0B : (0 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 0 < 30))
    hB30
  have h1B : (1 : PAM M) < B' :=
    lt_of_lt_of_le
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 1 < 30))
    hB30
  have h2B : (2 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 2 < 30))
    hB30
  have h3B : (3 : PAM M) < B' :=
    lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using natCast_lt_iff.mpr (by decide : 3 < 30))
    hB30
  have hb0c : hasBoundA 0 Ψc = 0 := hΨc_b 0 (lt_trans h0B hFB)
  have hb1c : hasBoundA 1 Ψc = 0 := hΨc_b 1 (lt_trans h1B hFB)
  have hb2c : hasBoundA 2 Ψc = 0 := hΨc_b 2 (lt_trans h2B hFB)
  have hb3c : hasBoundA 3 Ψc = 0 := hΨc_b 3 (lt_trans h3B hFB)
  have hΨc_u1 : usesVarA 1 Ψc = 0 := by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, hΨc_f1, hb1c]; simp [bOrA]
  let d₀ : PAM M := A + 3
  let h₀ : PAM M := A + 2
  let tmpl : PAM M := renameA r Ψc
  have hdh : d₀ ≠ h₀ := fun e ↦
    (by simpa only [Nat.cast_ofNat] using natCast_ne_pam' (M := M) (by decide : 3 ≠ 2) : (3 : PAM M)
      ≠ 2)
      ((add_left_inj_pam A).mp e)
  have hdB' : B' ≤ d₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 3)
  have hhB' : B' ≤ h₀ := le_trans (le_of_lt hAB) (le_add_right_pam A 2)
  have hpt : noPredA tmpl = 1 := noPredA_renameA hpΨc
  have hbd : hasBoundA d₀ tmpl = 0 := by
    have : d₀ = rEval r 3 := (hr_lt 3 h3B).symm
    rw [this, hasBoundA_renameA]; exact hb3c
  have hbh : hasBoundA h₀ tmpl = 0 := by
    have : h₀ = rEval r 2 := (hr_lt 2 h2B).symm
    rw [this, hasBoundA_renameA]; exact hb2c
  have hTmpl : ∀ w : PAM M, w < B' → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0 := by
    intro w hw _ _
    have : w = rEval r (A + w) := (hr_hi w hw).symm
    rw [this, usesVarA_renameA]
    exact usesVarA_eq_zero_of_ge (le_trans (le_of_lt hAΨc) (le_add_right_pam A w))
  -- Step 1: instantiate `d_core` via `(P)` (`ndp_to_ndProvA_instPred`) + `axPRawBound_sound`
  let d_bd := restrictBound_axPRaw d_core B hdB
  have hP_raw := ndp_to_ndProvA_instPred
    (AxA := fun ψ : PAM M ↦ NDProvA (CGB2AxNoPredA (M := M)) 0 ψ)
    (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0) (paFun_proj 0))
    (axPRawBound_sound hdB' hhB' hpt hTmpl)
    d_bd B (by rw [varBound_restrictBound_axPRaw]; exact hdB)
    (NDP.predLenOK_always d_bd) hdh hbd hbh hTmpl
  have hP0 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (instPredA 0 d₀ h₀ tmpl (foFormulaPToA (.imp repBisimCongrP (.imp repHsP
        (.ex 1 repBodyP))))) :=
    ndProvA_mapAx (paDef_ndProvA paDef_cgb2AxNoPredA (paFun_const 0) (paFun_proj 0))
      paDef_cgb2AxNoPredA (fun _ h ↦ h) (by simpa [ctxInstPredPToA] using hP_raw)
  -- Step 2: discharge `instPredA 0 d₀ h₀ tmpl (foFormulaPToA repBisimCongrP)`
  have hBisCongr := nd_repA_bisimCongr hB30 hAB hp1 hAφ1 hAΨc hΨ_iff hbd hbh hTmpl hr_hi
  -- Step 3: MP with `hBisCongr`
  rw [foFormulaPToA, instPredA_imp] at hP0
  have hP1 := ndProvA_impE hP0 hBisCongr
  have hP1_eq : instPredA 0 d₀ h₀ tmpl (foFormulaPToA (.imp repHsP (.ex 1 repBodyP))) =
      fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA (subst2A d₀ h₀ 3 2 tmpl) (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) (subst2A d₀ h₀ 3 2 tmpl))))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) (subst2A d₀ h₀ 3 2 tmpl))) (foMemQA 2 1))))) := by
    simp only [repHsP, repBodyP, repRsP, foFormulaPToA, foFormulaPToA_ex, foFormulaPToA_and,
      foFormulaPToA_toFormulaP, instPredA_imp, instPredA_all,
      instPredA_ex, instPredA_and, instPredA_foFormulaToA,
      instPredA_repPred]
    simp only [foFormulaToA_foBisim, foFormulaToA_foMemQ, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
  rw [hP1_eq] at hP1
  -- Step 4 & 5a: `substA 0 A` then `renameA r`
  have hP3 := nd_repA_step4_5a hB30 hAB hAΨc hAbis21 hAmem21 hAmem30 hb0c hb2c hb3c
    hbd hbh hTmpl hr_lt hr_hi hP1
  -- Step 5b: alpha-swap `A + 3 ↦ 3`, `A + 2 ↦ 2`, `A + 1 ↦ 1`
  have hAnt_iff := nd_repA_step5b_ant (lt_trans h3B hAB) hAΨc hΨc_f1 hΨc_u1
  have hCon_iff := nd_repA_step5b_con (lt_trans h3B hAB) hAΨc hΨc_f1 hΨc_u1
  have hP4 := ndProvA_impE (ndProvA_iffE1 (ndProvA_impCongr hAnt_iff hCon_iff)) hP3
  -- Step 5c: replace `Ψc` by `Ψ₀ = I.interpA (fAllA 1 φ)`
  have hΨ_back := ndProvA_iffSym hΨ_iff
  have hFin_iff : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA
        (fImpA
          (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψc (foBisimA 2 1)))))
          (fExA 1 (fAllA 2 (fAndA
            (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψc)))
            (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψc)) (foMemQA 2 1))))))
        (fImpA
          (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψ₀ (foBisimA 2 1)))))
          (fExA 1 (fAllA 2 (fAndA
            (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)))
            (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)) (foMemQA 2 1))))))) := by
    have hL := ndProvA_allCongr (ctxFreshA_zero 3) (ndProvA_exCongr (ctxFreshA_zero 1)
      (ndProvA_allCongr (ctxFreshA_zero 2)
        (ndProvA_impCongr hΨ_back (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foBisimA 2 1)))))
    have hRhs := ndProvA_exCongr (ctxFreshA_zero 3)
      (ndProvA_andCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 3 0)) hΨ_back)
    have hR := ndProvA_exCongr (ctxFreshA_zero 1) (ndProvA_allCongr (ctxFreshA_zero 2)
      (ndProvA_andCongr
        (ndProvA_impCongr (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)) hRhs)
        (ndProvA_impCongr hRhs (ndProvA_iffRefl (CGB2AxNoPredA (M := M)) 0 (foMemQA 2 1)))))
    exact ndProvA_impCongr hL hR
  have hP5 := ndProvA_impE (ndProvA_iffE1 hFin_iff) hP4
  have hGoal : (foBisimInterp M).interpA (foAxRepA φ) =
      fImpA
        (fAllA 3 (fExA 1 (fAllA 2 (fImpA Ψ₀ (foBisimA 2 1)))))
        (fExA 1 (fAllA 2 (fAndA
          (fImpA (foMemQA 2 1) (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)))
          (fImpA (fExA 3 (fAndA (foMemQA 3 0) Ψ₀)) (foMemQA 2 1))))) := by
    simp only [foAxRepA, foAxRepRhsA, FOInterpCode.interpA_imp, FOInterpCode.interpA_all,
      FOInterpCode.interpA_ex, FOInterpCode.interpA_and, FOInterpCode.interpA_eq,
      FOInterpCode.interpA_mem, foBisimInterp, Ψ₀, φ1, I]
  rwa [hGoal]

end RepInternal

end OpenTuring.Theory.ZF.ORear.Internal
