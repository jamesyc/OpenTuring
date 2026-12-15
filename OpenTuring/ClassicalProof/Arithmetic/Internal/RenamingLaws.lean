/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Internal.Substitution

/-! Extensionality and composition on the variable support of coded formulas. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

variable {M : Type} [PAStructure M] [PAModel M]

omit [PAModel M] in
private theorem paDef_ne {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun xs ↦ f xs ≠ g xs) :=
  paDef_not (paDef_eq hf hg)

theorem fListRenameA_congr {r₁ r₂ c : PAM M}
    (h : ∀ v : PAM M, fListHasA v c ≠ 0 → rEval r₁ v = rEval r₂ v) :
    fListRenameA r₁ c = fListRenameA r₂ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₁ r₂ : PAM M,
      (∀ v : PAM M, fListHasA v c₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      fListRenameA r₁ c₀ = fListRenameA r₂ c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        (∀ v : PAM M, fListHasA v (xs 0) ≠ 0 → rEval (xs 1) v = rEval (xs 2) v) →
        fListRenameA (xs 1) (xs 0) = fListRenameA (xs 2) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_fListHasA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 3)))
                    (paFun_rEval (paFun_proj 2) (paFun_proj (Fin.last 3))))))
        (paDef_eq (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0))
                  (paFun_fListRenameA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₁ r₂ h ↦ ?_) c r₁ r₂ h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero]
  · have hc' := fConsA_eta hc
    rw [hc'] at h ⊢
    rw [fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₁ (fListHeadA c₀) = rEval r₂ (fListHeadA c₀) := by
      apply h
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have htl : fListRenameA r₁ (fListTailA c₀) = fListRenameA r₂ (fListTailA c₀) := by
      refine ih (fListTailA c₀) (fListTailA_lt hc) r₁ r₂ fun v hv => h v ?_
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff] at hz
      exact hv hz.2
    rw [hhd, htl]

theorem fListRenameA_comp {r₁ r₂ r₃ c : PAM M}
    (h : ∀ v : PAM M, fListHasA v c ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) :
    fListRenameA r₂ (fListRenameA r₁ c) = fListRenameA r₃ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₁ r₂ r₃ : PAM M,
      (∀ v : PAM M, fListHasA v c₀ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) →
      fListRenameA r₂ (fListRenameA r₁ c₀) = fListRenameA r₃ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        (∀ v : PAM M, fListHasA v (xs 0) ≠ 0 → rEval (xs 2) (rEval (xs 1) v) = rEval (xs 3) v) →
        fListRenameA (xs 2) (fListRenameA (xs 1) (xs 0)) = fListRenameA (xs 3) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_fListHasA (paFun_proj (Fin.last 4)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 2) (paFun_rEval (paFun_proj 1) (paFun_proj
            (Fin.last 4))))
                    (paFun_rEval (paFun_proj 3) (paFun_proj (Fin.last 4))))))
        (paDef_eq (paFun_fListRenameA (paFun_proj 2) (paFun_fListRenameA (paFun_proj 1)
          (paFun_proj 0)))
                  (paFun_fListRenameA (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ forall_congr' fun r₃' ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₁ r₂ r₃ h ↦ ?_) c r₁ r₂ r₃ h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero]
  · have hc' := fConsA_eta hc
    rw [hc'] at h ⊢
    rw [fListRenameA_cons, fListRenameA_cons, fListRenameA_cons]
    have hhd : rEval r₂ (rEval r₁ (fListHeadA c₀)) = rEval r₃ (fListHeadA c₀) := by
      apply h
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have htl : fListRenameA r₂ (fListRenameA r₁ (fListTailA c₀)) =
      fListRenameA r₃ (fListTailA c₀) := by
      refine ih (fListTailA c₀) (fListTailA_lt hc) r₁ r₂ r₃ fun v hv => h v ?_
      rw [fListHasA_cons]
      intro hz
      rw [bOrA_zero_iff] at hz
      exact hv hz.2
    rw [hhd, htl]

theorem renameA_congr {r₁ r₂ φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r₁ v = rEval r₂ v) :
    renameA r₁ φ = renameA r₂ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₁ r₂ : PAM M,
      (∀ v : PAM M, usesVarA v φ₀ ≠ 0 → rEval r₁ v = rEval r₂ v) →
      renameA r₁ φ₀ = renameA r₂ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        (∀ v : PAM M, usesVarA v (xs 0) ≠ 0 → rEval (xs 1) v = rEval (xs 2) v) →
        renameA (xs 1) (xs 0) = renameA (xs 2) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_usesVarA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 1) (paFun_proj (Fin.last 3)))
                    (paFun_rEval (paFun_proj 2) (paFun_proj (Fin.last 3))))))
        (paDef_eq (paFun_renameA (paFun_proj 1) (paFun_proj 0))
                  (paFun_renameA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₁ r₂ h ↦ ?_) φ r₁ r₂ h
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [heq] at h ⊢
    rw [renameA_eq, renameA_eq]
    have h1 : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₁ (fArg2A c) = rEval r₂ (fArg2A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hmem] at h ⊢
    rw [renameA_mem, renameA_mem]
    have h1 : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₁ (fArg2A c) = rEval r₂ (fArg2A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hpred] at h ⊢
    rw [renameA_pred, renameA_pred]
    congr 1
    refine fListRenameA_congr fun v hv => h v ?_
    rw [usesVarA_pred]; exact hv
  · have hlt1 : fArg1A c < c := by
      have := lt_fImpA_left (fArg1A c) (fArg2A c); rwa [← himp] at this
    have hlt2 : fArg2A c < c := by
      have := lt_fImpA_right (fArg1A c) (fArg2A c); rwa [← himp] at this
    rw [himp] at h ⊢
    rw [renameA_imp, renameA_imp]
    have h1 : renameA r₁ (fArg1A c) = renameA r₂ (fArg1A c) := by
      refine ih _ hlt1 r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.1
    have h2 : renameA r₁ (fArg2A c) = renameA r₂ (fArg2A c) := by
      refine ih _ hlt2 r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [h1, h2]
  · have hlt : fArg2A c < c := by
      have := lt_fAllA_right (fArg1A c) (fArg2A c); rwa [← hall] at this
    rw [hall] at h ⊢
    rw [renameA_all, renameA_all]
    have hx : rEval r₁ (fArg1A c) = rEval r₂ (fArg1A c) := by
      apply h; rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff] at hz; exact hz.1 rfl
    have hb : renameA r₁ (fArg2A c) = renameA r₂ (fArg2A c) := by
      refine ih _ hlt r₁ r₂ fun v hv => h v ?_
      rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [hx, hb]

theorem renameA_comp {r₁ r₂ r₃ φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) :
    renameA r₂ (renameA r₁ φ) = renameA r₃ φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₁ r₂ r₃ : PAM M,
      (∀ v : PAM M, usesVarA v φ₀ ≠ 0 → rEval r₂ (rEval r₁ v) = rEval r₃ v) →
      renameA r₂ (renameA r₁ φ₀) = renameA r₃ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        (∀ v : PAM M, usesVarA v (xs 0) ≠ 0 → rEval (xs 2) (rEval (xs 1) v) = rEval (xs 3) v) →
        renameA (xs 2) (renameA (xs 1) (xs 0)) = renameA (xs 3) (xs 0)) :=
      paDef_imp
        (paDef_all (paDef_imp
          (paDef_ne (paFun_usesVarA (paFun_proj (Fin.last 4)) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_rEval (paFun_proj 2) (paFun_rEval (paFun_proj 1) (paFun_proj
            (Fin.last 4))))
                    (paFun_rEval (paFun_proj 3) (paFun_proj (Fin.last 4))))))
        (paDef_eq (paFun_renameA (paFun_proj 2) (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
                  (paFun_renameA (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₁' ↦ forall_congr' fun r₂' ↦ forall_congr' fun r₃' ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₁ r₂ r₃ h ↦ ?_) φ r₁ r₂ r₃ h
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [renameA_of_fTag_zero hz, renameA_of_fTag_zero hz, renameA_of_fTag_zero hz]
  · rw [heq] at h ⊢
    rw [renameA_eq, renameA_eq, renameA_eq]
    have h1 : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₂ (rEval r₁ (fArg2A c)) = rEval r₃ (fArg2A c) := by
      apply h; rw [usesVarA_eq]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hmem] at h ⊢
    rw [renameA_mem, renameA_mem, renameA_mem]
    have h1 : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.1 rfl
    have h2 : rEval r₂ (rEval r₁ (fArg2A c)) = rEval r₃ (fArg2A c) := by
      apply h; rw [usesVarA_mem]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hz
      exact hz.2 rfl
    rw [h1, h2]
  · rw [hpred] at h ⊢
    rw [renameA_pred, renameA_pred, renameA_pred]
    congr 1
    refine fListRenameA_comp fun v hv => h v ?_
    rw [usesVarA_pred]; exact hv
  · have hlt1 : fArg1A c < c := by
      have := lt_fImpA_left (fArg1A c) (fArg2A c); rwa [← himp] at this
    have hlt2 : fArg2A c < c := by
      have := lt_fImpA_right (fArg1A c) (fArg2A c); rwa [← himp] at this
    rw [himp] at h ⊢
    rw [renameA_imp, renameA_imp, renameA_imp]
    have h1 : renameA r₂ (renameA r₁ (fArg1A c)) = renameA r₃ (fArg1A c) := by
      refine ih _ hlt1 r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.1
    have h2 : renameA r₂ (renameA r₁ (fArg2A c)) = renameA r₃ (fArg2A c) := by
      refine ih _ hlt2 r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_imp]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [h1, h2]
  · have hlt : fArg2A c < c := by
      have := lt_fAllA_right (fArg1A c) (fArg2A c); rwa [← hall] at this
    rw [hall] at h ⊢
    rw [renameA_all, renameA_all, renameA_all]
    have hx : rEval r₂ (rEval r₁ (fArg1A c)) = rEval r₃ (fArg1A c) := by
      apply h; rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff, bEqA_zero_iff] at hz; exact hz.1 rfl
    have hb : renameA r₂ (renameA r₁ (fArg2A c)) = renameA r₃ (fArg2A c) := by
      refine ih _ hlt r₁ r₂ r₃ fun v hv => h v ?_
      rw [usesVarA_all]; intro hz; rw [bOrA_zero_iff] at hz; exact hv hz.2
    rw [hx, hb]

theorem renameA_eq_self {r φ : PAM M}
    (h : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval r v = v) : renameA r φ = φ := by
  have hc := renameA_congr (r₁ := r) (r₂ := 0) (φ := φ) fun v hv => by
    rw [rEval_zero]; exact h v hv
  rwa [renameA_zero] at hc

end OpenTuring.ClassicalProof.Arithmetic.Internal
