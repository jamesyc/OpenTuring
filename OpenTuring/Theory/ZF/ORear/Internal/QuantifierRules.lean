/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Internal.FormulaTranslation

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

/-! ## Equality, Formula Depth, `noCapA`, Vacuous Quantification, and `allE` -/

section Quantifiers

variable {M : Type} [PAStructure M] [PAModel M]

def fDepthStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = max r₁ r₂ + 1) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁ + 1)

theorem fDepthStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : fDepthStep L₁ c arg res) : fDepthStep L₂ c arg res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem fDepthStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : fDepthStep L₁ c arg r₁) (h2 : fDepthStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | exact False.elim (pam_le3_ne4 ht1 ht2)
  | exact False.elim (pam_le3_ne5 ht1 ht2)
  | exact False.elim (pam_le3_ne4 ht2 ht1)
  | exact False.elim (pam_le3_ne5 ht2 ht1)
  | (exfalso; have heq := ht1.symm.trans ht2;
     try rw [pam_cast_4] at heq; try rw [pam_cast_5] at heq;
     exact absurd (natCast_inj_pam.mp heq) (by decide))
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

noncomputable def fDepthSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := fDepthStep
  mono := fDepthStep_mono
  det := fDepthStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd0 := paDef_and (paDef_le htag (paFun_const 3)) (paDef_eq hfr (paFun_const 0))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_add (paFun_max (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4)))
              (paFun_const 1)))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_add (paFun_proj (Fin.last 3)) (paFun_const 1)))))
    exact paDef_or hd0 (paDef_or hd4 hd5)
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact zero_le_pam 3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_1_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht]; exact pam_2_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := fDepthStep) fDepthStep_mono c arg 0
          (Or.inl ⟨by rw [ht], rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := fDepthStep) fDepthStep_mono ht1 hl1 ht2 hl2 c arg
          (max r1 r2 + 1) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := fDepthStep) fDepthStep_mono ht1 hl1 c arg (r1 + 1)
          hlt.2 (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

noncomputable def fDepthA (φ : PAM M) : PAM M :=
  (fDepthSpec M).eval φ 0

theorem paFun_fDepthA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ fDepthA (fφ xs)) :=
  (fDepthSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem fDepthA_of_fTag_le_three {φ : PAM M} (hle : fTagA φ ≤ 3) :
    fDepthA φ = 0 := by
  have h := (fDepthSpec M).spec φ 0
  unfold fDepthA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4 hle ht)
  · exact False.elim (pam_le3_ne5 hle ht)

@[simp] theorem fDepthA_imp (φ ψ : PAM M) :
    fDepthA (fImpA φ ψ) = max (fDepthA φ) (fDepthA ψ) + 1 := by
  have h := (fDepthSpec M).spec (fImpA φ ψ) 0
  unfold fDepthA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (pam_le3_ne4 ht (fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem fDepthA_all (x φ : PAM M) :
    fDepthA (fAllA x φ) = fDepthA φ + 1 := by
  have h := (fDepthSpec M).spec (fAllA x φ) 0
  unfold fDepthA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (pam_le3_ne5 ht (fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem fDepthA_substA (x y φ : PAM M) : fDepthA (substA x y φ) = fDepthA φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, fDepthA (substA x₀ y₀ φ₀) = fDepthA φ₀) :=
    by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fDepthA (substA (xs 1) (xs 2) (xs 0)) = fDepthA (xs 0)) :=
      paDef_eq (paFun_fDepthA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
        (paFun_fDepthA (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ ↦ ?_) φ x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, fDepthA_of_fTag_le_three (by simp [pam_1_le_3]),
      fDepthA_of_fTag_le_three (by simp [pam_1_le_3])]
  · rw [h, substA_mem, fDepthA_of_fTag_le_three (by simp [pam_2_le_3]),
      fDepthA_of_fTag_le_three (by simp [pam_2_le_3])]
  · rw [h, substA_pred, fDepthA_of_fTag_le_three (by simp), fDepthA_of_fTag_le_three (by simp)]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, fDepthA_imp]
    conv_rhs => rw [h, fDepthA_imp]
    rw [ih _ hlt₁ x₀ y₀, ih _ hlt₂ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, fDepthA_all]
    split_ifs
    · rw [fDepthA_all]
    · rw [fDepthA_all, ih _ hlt₂ x₀ y₀]

def noCapStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 1) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
    res = bOrA (bEqA (fArg1A c) (mUnpair arg).1)
      (bOrA (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))
        (bAndA (bNotA (bEqA (fArg1A c) (mUnpair arg).2)) r₁)))

theorem noCapStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : noCapStep L₁ c arg res) : noCapStep L₂ c arg res := by
  rcases h with h0 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩)

theorem noCapStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : noCapStep L₁ c arg r₁) (h2 : noCapStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | exact False.elim (pam_le3_ne4 ht1 ht2)
  | exact False.elim (pam_le3_ne5 ht1 ht2)
  | exact False.elim (pam_le3_ne4 ht2 ht1)
  | exact False.elim (pam_le3_ne5 ht2 ht1)
  | (exfalso; have heq := ht1.symm.trans ht2;
     try rw [pam_cast_4] at heq; try rw [pam_cast_5] at heq;
     exact absurd (natCast_inj_pam.mp heq) (by decide))
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

noncomputable def noCapSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := noCapStep
  mono := noCapStep_mono
  det := noCapStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hx := paFun_mUnpair_fst hfa
    have hy := paFun_mUnpair_snd hfa
    have hd0 := paDef_and (paDef_le htag (paFun_const 3)) (paDef_eq hfr (paFun_const 1))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfa)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_bAndA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_bOrA (paFun_bEqA (paFun_weaken ha1) (paFun_weaken hx))
            (paFun_bOrA (paFun_bNotA (paFun_hasFreeA (paFun_weaken hx) (paFun_weaken ha2)))
              (paFun_bAndA (paFun_bNotA (paFun_bEqA (paFun_weaken ha1) (paFun_weaken hy)))
                (paFun_proj (Fin.last 3))))))))
    exact paDef_or hd0 (paDef_or hd4 hd5)
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact zero_le_pam 3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact pam_1_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht]; exact pam_2_le_3, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := noCapStep) noCapStep_mono c arg 1
          (Or.inl ⟨by rw [ht], rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := noCapStep) noCapStep_mono ht1 hl1 ht2 hl2 c arg
          (bAndA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      let res := bOrA (bEqA (fArg1A c) (mUnpair arg).1)
        (bOrA (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))
          (bAndA (bNotA (bEqA (fArg1A c) (mUnpair arg).2)) r1))
      obtain ⟨n, a, d, r', htr, hb, _⟩ :=
        treeTrace_extend1 (Step := noCapStep) noCapStep_mono ht1 hl1 c arg res hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, r', htr, hb⟩

noncomputable def noCapA (x y φ : PAM M) : PAM M :=
  (noCapSpec M).eval φ (mPair x y)

theorem paFun_noCapA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ noCapA (fx xs) (fy xs) (fφ xs)) :=
  (noCapSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem noCapA_of_fTag_le_three {x y φ : PAM M} (hle : fTagA φ ≤ 3) :
    noCapA x y φ = 1 := by
  have h := (noCapSpec M).spec φ (mPair x y)
  unfold noCapA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4 hle ht)
  · exact False.elim (pam_le3_ne5 hle ht)

@[simp] theorem noCapA_imp (x y φ ψ : PAM M) :
    noCapA x y (fImpA φ ψ) = bAndA (noCapA x y φ) (noCapA x y ψ) := by
  have h := (noCapSpec M).spec (fImpA φ ψ) (mPair x y)
  unfold noCapA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (pam_le3_ne4 ht (fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem noCapA_all (x y w φ : PAM M) :
    noCapA x y (fAllA w φ) =
      bOrA (bEqA w x) (bOrA (bNotA (hasFreeA x φ)) (bAndA (bNotA (bEqA w y)) (noCapA x y φ))) := by
  have h := (noCapSpec M).spec (fAllA w φ) (mPair x y)
  unfold noCapA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (pam_le3_ne5 ht (fTagA_all w φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all w φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all, fArg2A_all, mUnpair_mPair] at hr; dsimp only at hr
    rw [hr, hr1]

private theorem noCapA_eq_one_of_ne_zero {x y φ : PAM M} (h : noCapA x y φ ≠ 0) :
    noCapA x y φ = 1 := by
  have hs := (noCapSpec M).spec φ (mPair x y)
  unfold noCapA at h ⊢
  rcases hs with ⟨_, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, hr⟩
  · exact hr
  · rw [hr] at h ⊢; unfold bAndA at h ⊢; split_ifs at h ⊢ <;> first | exact absurd rfl h | rfl
  · rw [hr] at h ⊢; unfold bOrA at h ⊢; split_ifs at h ⊢ <;> first | exact absurd rfl h | rfl

private theorem bOrA_ne_zero_mp {a b : PAM M} (h : bOrA a b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  unfold bOrA at h; split_ifs at h with ha hb
  · exact absurd rfl h
  · exact Or.inr hb
  · exact Or.inl ha

private theorem bAndA_ne_zero_mp {a b : PAM M} (h : bAndA a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  unfold bAndA at h; split_ifs at h with ha hb
  · exact absurd rfl h
  · exact absurd rfl h
  · exact ⟨ha, hb⟩

private theorem bEqA_ne_zero_mp {a b : PAM M} (h : bEqA a b ≠ 0) : a = b := by
  unfold bEqA at h; split_ifs at h with he
  · exact he
  · exact absurd rfl h

private theorem bNotA_ne_zero_mp {a : PAM M} (h : bNotA a ≠ 0) : a = 0 := by
  unfold bNotA at h; split_ifs at h with hz
  · exact hz
  · exact absurd rfl h

theorem noCapA_of_hasBound_zero {x y φ : PAM M} (hb : hasBoundA y φ = 0) : noCapA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasBoundA y₀ φ₀ = 0 → noCapA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 2) (xs 0) = 0 → noCapA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hbd ↦ ?_) φ x y hb
  rcases fCasesA c with hz | h | h | h | h | h
  · exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbd
    rw [h, noCapA_imp, ih _ hlt₁ x₀ y₀ hbd.1, ih _ hlt₂ x₀ y₀ hbd.2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd
    rw [h, noCapA_all, ih _ hlt₂ x₀ y₀ hbd.2]
    simp [bEqA, bNotA, bAndA, bOrA, hbd.1.symm, one_ne_zero_pam]

theorem noCapA_substA_fresh {x y φ : PAM M} (hu : usesVarA y φ = 0) :
    noCapA y x (substA x y φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
      usesVarA y₀ φ₀ = 0 → noCapA y₀ x₀ (substA x₀ y₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 → noCapA (xs 2) (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_noCapA (paFun_proj 2) (paFun_proj 1) (paFun_substA (paFun_proj 1) (paFun_proj 2)
            (paFun_proj 0)))
          (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ huy ↦ ?_) φ x y hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]; exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h, substA_eq]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h, substA_mem]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h, substA_pred]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at huy
    rw [h, substA_imp, noCapA_imp, ih _ hlt₁ x₀ y₀ huy.1, ih _ hlt₂ x₀ y₀ huy.2]
    simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huy
    rw [h, substA_all]
    by_cases hx : fArg1A c = x₀
    · rw [ite_eq_left hx, noCapA_all]
      have hfr : hasFreeA y₀ (fArg2A c) = 0 := hasFreeA_eq_zero_of_usesVarA huy.2
      simp [bOrA, bNotA, hfr, one_ne_zero_pam]
    · rw [ite_eq_right hx, noCapA_all, ih _ hlt₂ x₀ y₀ huy.2]
      have hwy : fArg1A c ≠ y₀ := huy.1.symm
      simp [bOrA, bNotA, bAndA, bEqA, hx, one_ne_zero_pam]

theorem mzf_vacuous_neg {x A : PAM M} (h : MZFProvable (mZfImp A (mZfAll x A))) :
    MZFProvable (mZfImp (mZfNot A) (mZfAll x (mZfNot A))) := by
  have h1 : MZFProvable (mZfImp (mZfAll x (mZfNot (mZfAll x A))) (mZfAll x (mZfNot A))) :=
    mzf_gen_imp x (mzf_contrapose h)
  have hb6c : MZFProvable (mZfImp (mZfEx x (mZfAll x A)) A) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, A, rfl⟩))))))))
  have h2 : MZFProvable (mZfImp (mZfNot A) (mZfAll x (mZfNot (mZfAll x A)))) :=
    mzf_tr (mzf_contrapose hb6c) (mzf_dne (mZfAll x (mZfNot (mZfAll x A))))
  exact mzf_tr h2 h1

theorem mzf_ex_all_elim {x A : PAM M} (h : MZFProvable (mZfImp A (mZfAll x A))) :
    MZFProvable (mZfImp (mZfEx x A) A) :=
  mzf_tr (mzf_contrapose (mzf_vacuous_neg h)) (mzf_dne A)

theorem mzf_b6a_eq {x y z : PAM M} (hxz : x ≠ z) (hzy : z ≠ y) :
    MZFProvable (mZfImp (mZfEq x y) (mZfAll z (mZfEq x y))) :=
  mzf_andE1 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, hxz, hzy, rfl⟩)))))))

theorem mzf_b6a_mem {x y z : PAM M} (hxz : x ≠ z) (hzy : z ≠ y) :
    MZFProvable (mZfImp (mZfMem x y) (mZfAll z (mZfMem x y))) :=
  mzf_andE2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, hxz, hzy, rfl⟩)))))))

theorem mzf_eqTrans (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfEq x z) (mZfEq y z))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z,
    rfl⟩))))))))))

theorem mzf_eqMemL (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfMem x z) (mZfMem y z))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,
    y, z, rfl⟩)))))))))))

theorem mzf_eqMemR (x y z : PAM M) :
    MZFProvable (mZfImp (mZfEq x y) (mZfImp (mZfMem z x) (mZfMem z y))) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨x, y, z, rfl⟩))))))))))))

theorem mzf_eqRefl (x : PAM M) : MZFProvable (mZfEq x x) := by
  let z := x + 1
  have hxz : x ≠ z := ne_of_lt (lt_succ_self_pam x)
  have hzx : z ≠ x := hxz.symm
  have hb7 : MZFProvable (mZfEx z (mZfEq z x)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, x,
      rfl⟩)))))))))
  have hw : MZFProvable (mZfImp (mZfEq z x) (mZfEq x x)) :=
    mzf_mp (mzf_w (mZfEq z x) (mZfEq x x)) (mzf_eqTrans z x x)
  have hex : MZFProvable (mZfEx z (mZfEq x x)) := mzf_mp (mzf_gen_ex z hw) hb7
  exact mzf_mp (mzf_ex_all_elim (mzf_b6a_eq hxz hzx)) hex

theorem mzf_eqSym (x y : PAM M) : MZFProvable (mZfImp (mZfEq x y) (mZfEq y x)) :=
  mzf_mp (mzf_swap (mZfEq x y) (mZfEq x x) (mZfEq y x) |> fun h ↦
    mzf_mp h (mzf_eqTrans x y x)) (mzf_eqRefl x)

theorem mzf_leibniz {x y z φ : PAM M} (hy : noCapA x y φ = 1) (hz : noCapA x z φ = 1) :
    MZFProvable (mZfImp (mZfEq y z)
      (mZfImp (toZFCodeA (substA x y φ)) (toZFCodeA (substA x z φ)))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M,
      noCapA x₀ y₀ φ₀ = 1 → noCapA x₀ z₀ φ₀ = 1 →
      MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (toZFCodeA (substA x₀ y₀ φ₀)) (toZFCodeA (substA x₀ z₀ φ₀))))) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        noCapA (xs 1) (xs 2) (xs 0) = 1 → noCapA (xs 1) (xs 3) (xs 0) = 1 →
        MZFProvable (mZfImp (mZfEq (xs 2) (xs 3))
          (mZfImp (toZFCodeA (substA (xs 1) (xs 2) (xs 0)))
                  (toZFCodeA (substA (xs 1) (xs 3) (xs 0)))))) :=
      paDef_imp (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))
        (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0))
          (paFun_const 1))
          (paDef_mzfProvable (paFun_mPair
            (paFun_mPair (paFun_mPair (paFun_mPair (paFun_proj 2) (paFun_proj 3)) (paFun_const 0))
              (paFun_mPair
                (paFun_mPair
                  (paFun_toZFCodeA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
                  (paFun_toZFCodeA (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0))))
                (paFun_const 2)))
            (paFun_const 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ z₀ hcy hcz ↦ ?_) φ x y z hy hz
  rcases fCasesA c with hz0 | h | h | h | h | h
  · rw [substA_of_fTag_zero hz0, substA_of_fTag_zero hz0]
    exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_eq, substA_eq, toZFCodeA_eq, toZFCodeA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      exact mzf_mp (mzf_k _ _) (mzf_mp (mzf_k _ _) (mzf_eqRefl z₀))
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
      exact mzf_eqTrans y₀ z₀ (fArg2A c)
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
      have hsw := mzf_mp (mzf_swap (mZfEq y₀ (fArg1A c)) (mZfEq y₀ z₀) (mZfEq (fArg1A c) z₀))
        (mzf_eqTrans y₀ (fArg1A c) z₀)
      have hpref := mzf_mp
        (mzf_b1 (mZfEq (fArg1A c) y₀) (mZfEq y₀ (fArg1A c)) (mZfEq (fArg1A c) z₀))
        (mzf_eqSym (fArg1A c) y₀)
      exact mzf_tr hsw hpref
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_mem, substA_mem, toZFCodeA_mem, toZFCodeA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
      -- y=z -> y∈y -> z∈y -> z∈z
      have h1 := mzf_eqMemL y₀ z₀ y₀
      have h2 := mzf_eqMemR y₀ z₀ z₀
      have h3 : MZFProvable (mZfImp (mZfEq y₀ z₀) (mZfImp (mZfMem z₀ y₀) (mZfMem z₀ z₀))) := h2
      have h4 : MZFProvable (mZfImp (mZfEq y₀ z₀) (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ z₀))) :=
        mzf_mp (mzf_s (mZfEq y₀ z₀) (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ y₀))
            (mZfImp (mZfMem y₀ y₀) (mZfMem z₀ z₀)))
          (mzf_tr h2 (mzf_prefix (mZfMem z₀ y₀) (mZfMem z₀ z₀) (mZfMem y₀ y₀)))
          |> fun comb ↦ mzf_mp comb h1
      exact h4
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
      exact mzf_eqMemL y₀ z₀ (fArg2A c)
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
      exact mzf_eqMemR y₀ z₀ (fArg1A c)
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
  · rw [h, substA_pred, substA_pred, toZFCodeA_pred, toZFCodeA_pred]
    exact mzf_mp (mzf_k _ _) (mzf_id _)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_imp, bAndA_eq_one_iff] at hcy hcz
    rw [h, substA_imp, substA_imp, toZFCodeA_imp, toZFCodeA_imp]
    have h1 := mzf_tr (mzf_eqSym y₀ z₀)
      (ih _ hlt₁ x₀ z₀ y₀ (noCapA_eq_one_of_ne_zero hcz.1) (noCapA_eq_one_of_ne_zero hcy.1))
    have h2 := ih _ hlt₂ x₀ y₀ z₀ (noCapA_eq_one_of_ne_zero hcy.2) (noCapA_eq_one_of_ne_zero hcz.2)
    have g1 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ y₀ (fArg2A c)))))) :=
      mzf_tr h1 (mzf_b1 (toZFCodeA (substA x₀ z₀ (fArg1A c)))
        (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
    have g2 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ z₀ (fArg2A c)))))) :=
      mzf_tr h2 (mzf_prefix _ _ _)
    have g12 : MZFProvable (mZfImp (mZfEq y₀ z₀)
        (mZfImp (mZfImp (toZFCodeA (substA x₀ y₀ (fArg1A c))) (toZFCodeA (substA x₀ y₀ (fArg2A c))))
                (mZfImp (toZFCodeA (substA x₀ z₀ (fArg1A c)))
                  (toZFCodeA (substA x₀ z₀ (fArg2A c)))))) :=
      mzf_mp (mzf_s (mZfEq y₀ z₀) _ _)
        (mzf_tr g2 (mzf_prefix _ _ _)) |> fun hh ↦ mzf_mp hh g1
    exact g12
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_all, bOrA_eq_one_iff] at hcy hcz
    by_cases hwx : fArg1A c = x₀
    · rw [h, substA_all, substA_all, ite_eq_left hwx, ite_eq_left hwx]
      exact mzf_mp (mzf_k _ _) (mzf_id _)
    · by_cases hfr : hasFreeA x₀ (fArg2A c) = 0
      · rw [h, substA_all, substA_all, ite_eq_right hwx, ite_eq_right hwx, substA_noop hfr,
          substA_noop hfr]
        exact mzf_mp (mzf_k _ _) (mzf_id _)
      · have hy' : fArg1A c ≠ y₀ ∧ noCapA x₀ y₀ (fArg2A c) = 1 := by
          rcases hcy with h1 | h2
          · exact absurd (bEqA_ne_zero_mp h1) hwx
          · rcases bOrA_ne_zero_mp h2 with h0 | h2'
            · exact absurd (bNotA_ne_zero_mp h0) hfr
            · have ⟨hne, hnc⟩ := bAndA_ne_zero_mp h2'
              exact ⟨(bEqA_zero_iff _ _).mp (bNotA_ne_zero_mp hne), noCapA_eq_one_of_ne_zero hnc⟩
        have hz' : fArg1A c ≠ z₀ ∧ noCapA x₀ z₀ (fArg2A c) = 1 := by
          rcases hcz with h1 | h2
          · exact absurd (bEqA_ne_zero_mp h1) hwx
          · rcases bOrA_ne_zero_mp h2 with h0 | h2'
            · exact absurd (bNotA_ne_zero_mp h0) hfr
            · have ⟨hne, hnc⟩ := bAndA_ne_zero_mp h2'
              exact ⟨(bEqA_zero_iff _ _).mp (bNotA_ne_zero_mp hne), noCapA_eq_one_of_ne_zero hnc⟩
        have ihb := ih _ hlt₂ x₀ y₀ z₀ hy'.2 hz'.2
        have hall_imp := mzf_tr (mzf_gen_imp (fArg1A c) ihb) (mzf_b4 (fArg1A c) _ _)
        have hvac := mzf_b6a_eq hy'.1.symm hz'.1
        rw [h, substA_all, substA_all, ite_eq_right hwx, ite_eq_right hwx, toZFCodeA_all,
          toZFCodeA_all]
        exact mzf_tr hvac hall_imp

end Quantifiers


section Quantifiers2


variable {M : Type} [PAStructure M] [PAModel M]

theorem noCapA_self (x φ : PAM M) : noCapA x x φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ : PAM M, noCapA x₀ x₀ φ₀ = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ noCapA (xs 1) (xs 1) (xs 0) = 1) :=
      paDef_eq (paFun_noCapA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_const 1)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ ↦ ?_) φ x
  rcases fCasesA c with hz | h | h | h | h | h
  · exact noCapA_of_fTag_le_three (by rw [hz]; exact zero_le_pam 3)
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_1_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp [pam_2_le_3])
  · rw [h]; exact noCapA_of_fTag_le_three (by simp)
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_imp, ih _ hlt₁ x₀, ih _ hlt₂ x₀]; simp [bAndA, one_ne_zero_pam]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noCapA_all, ih _ hlt₂ x₀]
    by_cases hwx : fArg1A c = x₀
    · simp [bEqA, bOrA, hwx, one_ne_zero_pam]
    · simp [bEqA, bOrA, bNotA, bAndA, hwx, one_ne_zero_pam]

theorem mzf_contra_thm (P Q : PAM M) :
    MZFProvable (mZfImp (mZfImp P Q) (mZfImp (mZfNot Q) (mZfNot P))) :=
  mzf_tr (mzf_tr (mzf_prefix Q (mZfImp (mZfNot Q) (mZfNot P)) P |> fun h ↦
      mzf_mp h (mzf_b3 Q (mZfNot P)))
    (mzf_swap P (mZfNot Q) (mZfNot P)))
    (mzf_mp (mzf_prefix (mZfImp P (mZfNot P)) (mZfNot P) (mZfNot Q)) (mzf_absurd P))

private theorem mzf_ex_of_leibniz_x {x y A B : PAM M}
    (hleib : MZFProvable (mZfImp (mZfEq x y) (mZfImp A B))) :
    MZFProvable (mZfImp (mZfAll x A) (mZfEx x B)) := by
  have h1 : MZFProvable (mZfImp (mZfAll x A) (mZfAll x (mZfImp (mZfEq x y) B))) :=
    mzf_gen_imp x (mzf_mp (mzf_swap (mZfEq x y) A B) hleib)
  have h2 : MZFProvable (mZfImp (mZfAll x (mZfImp (mZfEq x y) B))
      (mZfAll x (mZfImp (mZfNot B) (mZfNot (mZfEq x y))))) :=
    mzf_gen_imp x (mzf_contra_thm (mZfEq x y) B)
  have h3 : MZFProvable (mZfImp (mZfAll x (mZfImp (mZfNot B) (mZfNot (mZfEq x y))))
      (mZfImp (mZfEx x (mZfEq x y)) (mZfEx x B))) :=
    mzf_tr (mzf_b4 x (mZfNot B) (mZfNot (mZfEq x y)))
      (mzf_contra_thm (mZfAll x (mZfNot B)) (mZfAll x (mZfNot (mZfEq x y))))
  have hb7 : MZFProvable (mZfEx x (mZfEq x y)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y,
      rfl⟩)))))))))
  exact mzf_mp (mzf_mp (mzf_swap (mZfAll x A) (mZfEx x (mZfEq x y)) (mZfEx x B))
    (mzf_tr h1 (mzf_tr h2 h3))) hb7

theorem mzf_vacuous (x φ : PAM M) (hf : hasFreeA x φ = 0) :
    MZFProvable (mZfImp (toZFCodeA φ) (mZfAll x (toZFCodeA φ))) := by
  have hdef : PADef1 (fun d₀ : PAM M ↦ ∀ φ₀ x₀ : PAM M, fDepthA φ₀ = d₀ → hasFreeA x₀ φ₀ = 0 →
      MZFProvable (mZfImp (toZFCodeA φ₀) (mZfAll x₀ (toZFCodeA φ₀)))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fDepthA (xs 1) = xs 0 → hasFreeA (xs 2) (xs 1) = 0 →
        MZFProvable (mZfImp (toZFCodeA (xs 1)) (mZfAll (xs 2) (toZFCodeA (xs 1))))) :=
      (paDef_imp (paDef_eq (paFun_fDepthA (paFun_proj 1)) (paFun_proj 0))
        (paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 2) (paFun_proj 1)) (paFun_const 0))
          (paDef_mzfProvable (paFun_mPair
            (paFun_mPair (paFun_toZFCodeA (paFun_proj 1))
              (paFun_mPair (paFun_mPair (paFun_proj 2) (paFun_toZFCodeA (paFun_proj 1)))
                (paFun_const 4)))
            (paFun_const 2)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun φ₀ ↦ forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun d₀ ih φ₀ x₀ hd₀ hfr ↦ ?_) (fDepthA φ) φ x rfl hf
  rcases fCasesA φ₀ with hz | h | h | h | h | h
  · rw [toZFCodeA_of_fTag_zero hz]
    exact mzf_bot_elim _
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, toZFCodeA_eq]
    exact mzf_b6a_eq hfr.1.symm hfr.2
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, toZFCodeA_mem]
    exact mzf_b6a_mem hfr.1.symm hfr.2
  · rw [h, toZFCodeA_pred]
    exact mzf_bot_elim _
  · have hd1 : fDepthA (fArg1A φ₀) < d₀ := by
      calc fDepthA (fArg1A φ₀)
        _ ≤ max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) := le_max_left _ _
        _ < max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = fDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    have hd2 : fDepthA (fArg2A φ₀) < d₀ := by
      calc fDepthA (fArg2A φ₀)
        _ ≤ max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) := le_max_right _ _
        _ < max (fDepthA (fArg1A φ₀)) (fDepthA (fArg2A φ₀)) + 1 := lt_succ_self_pam _
        _ = fDepthA (fImpA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_imp _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfr
    have h1 := ih _ hd1 _ x₀ rfl hfr.1
    have h2 := ih _ hd2 _ x₀ rfl hfr.2
    have hL : MZFProvable (mZfImp (mZfNot (toZFCodeA (fArg1A φ₀)))
        (mZfAll x₀ (mZfImp (toZFCodeA (fArg1A φ₀)) (toZFCodeA (fArg2A φ₀))))) :=
      mzf_tr (mzf_vacuous_neg h1) (mzf_gen_imp x₀ (mzf_not_imp _ _))
    have hR : MZFProvable (mZfImp (toZFCodeA (fArg2A φ₀))
        (mZfAll x₀ (mZfImp (toZFCodeA (fArg1A φ₀)) (toZFCodeA (fArg2A φ₀))))) :=
      mzf_tr h2 (mzf_gen_imp x₀ (mzf_k _ _))
    rw [h, toZFCodeA_imp]
    exact mzf_case_split hL hR
  · have hd2 : fDepthA (fArg2A φ₀) < d₀ := by
      calc fDepthA (fArg2A φ₀)
        _ < fDepthA (fArg2A φ₀) + 1 := lt_succ_self_pam _
        _ = fDepthA (fAllA (fArg1A φ₀) (fArg2A φ₀)) := (fDepthA_all _ _).symm
        _ = d₀ := by rw [← h, hd₀]
    let body₀ := fArg2A φ₀
    let z₀ := fArg1A φ₀
    by_cases hzx : z₀ = x₀
    · let y := max (freshVarA body₀) (x₀ + 1)
      have hy_gt : x₀ < y := lt_of_lt_of_le (lt_succ_self_pam x₀) (le_max_right _ _)
      have hxy : x₀ ≠ y := ne_of_lt hy_gt
      have huy : usesVarA y body₀ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
      have hby : hasBoundA y body₀ = 0 := hasBoundA_eq_zero_of_usesVarA huy
      have hfry : hasFreeA y body₀ = 0 := hasFreeA_eq_zero_of_usesVarA huy
      let body₁ := substA x₀ y body₀
      have hd_b1 : fDepthA body₁ < d₀ := by rw [fDepthA_substA]; exact hd2
      have hfrx1 : hasFreeA x₀ body₁ = 0 := hasFreeA_substA_self hxy hby
      have ih_y := ih _ hd2 body₀ y rfl hfry
      have ih_x1 := ih _ hd_b1 body₁ x₀ rfl hfrx1
      have hb6b₁ : MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀))
          (mZfAll y (mZfAll x₀ (toZFCodeA body₀)))) :=
        mzf_tr (mzf_gen_imp x₀ ih_y)
          (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x₀, y, toZFCodeA body₀,
            rfl⟩))))))))
      have hb6b₂ : MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁))
          (mZfAll x₀ (mZfAll y (toZFCodeA body₁)))) :=
        mzf_tr (mzf_gen_imp y ih_x1)
          (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, x₀, toZFCodeA body₁,
            rfl⟩))))))))
      have hleib_fwd :
        MZFProvable (mZfImp (mZfEq x₀ y) (mZfImp (toZFCodeA body₀) (toZFCodeA body₁))) := by
        have hl := mzf_leibniz (noCapA_self x₀ body₀) (noCapA_of_hasBound_zero hby)
        rwa [substA_self] at hl
      have hinst_fwd : MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀)) (toZFCodeA body₁)) :=
        mzf_tr (mzf_ex_of_leibniz_x hleib_fwd) (mzf_ex_all_elim ih_x1)
      have h_fwd :
        MZFProvable (mZfImp (mZfAll x₀ (toZFCodeA body₀)) (mZfAll y (toZFCodeA body₁))) :=
        mzf_tr hb6b₁ (mzf_gen_imp y hinst_fwd)
      have hleib_bwd :
        MZFProvable (mZfImp (mZfEq y x₀) (mZfImp (toZFCodeA body₁) (toZFCodeA body₀))) := by
        have hl := mzf_leibniz (noCapA_self y body₁) (noCapA_substA_fresh huy)
        have hsub : substA y x₀ body₁ = body₀ := by
          dsimp only [body₁]; rw [substA_cancel huy, substA_self]
        rwa [substA_self, hsub] at hl
      have hinst_bwd : MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁)) (toZFCodeA body₀)) :=
        mzf_tr (mzf_ex_of_leibniz_x hleib_bwd) (mzf_ex_all_elim ih_y)
      have h_bwd :
        MZFProvable (mZfImp (mZfAll y (toZFCodeA body₁)) (mZfAll x₀ (toZFCodeA body₀))) :=
        mzf_tr hb6b₂ (mzf_gen_imp x₀ hinst_bwd)
      have hres := mzf_tr (mzf_tr h_fwd hb6b₂) (mzf_gen_imp x₀ h_bwd)
      rw [h, toZFCodeA_all]
      dsimp only [z₀, body₀] at hzx hres
      rwa [hzx]
    · rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff] at hfr
      have hfr2 : hasFreeA x₀ body₀ = 0 := by
        rcases hfr with hbad | ok
        · exact absurd (bEqA_ne_zero_mp hbad).symm hzx
        · exact ok
      have ih_b := ih _ hd2 body₀ x₀ rfl hfr2
      have hb6b : MZFProvable (mZfImp (mZfAll z₀ (mZfAll x₀ (toZFCodeA body₀)))
          (mZfAll x₀ (mZfAll z₀ (toZFCodeA body₀)))) :=
        mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z₀, x₀, toZFCodeA body₀,
          rfl⟩)))))))
      rw [h, toZFCodeA_all]
      exact mzf_tr (mzf_gen_imp z₀ ih_b) hb6b

theorem mzf_allE {x y φ : PAM M} (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    MZFProvable (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ))) := by
  let w := max (freshVarA φ) (max x y + 1)
  have hwx : x ≠ w :=
    ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
    (le_max_right _ _))
  have hwy : w ≠ y :=
    (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
    (le_max_right _ _))).symm
  have huw : usesVarA w φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hbw : hasBoundA w φ = 0 := hasBoundA_eq_zero_of_usesVarA huw
  have hfrw : hasFreeA w φ = 0 := hasFreeA_eq_zero_of_usesVarA huw
  have hfr_sub_x : hasFreeA x (substA x w φ) = 0 := hasFreeA_substA_self hwx hbw
  have hvac_x :
    MZFProvable (mZfImp (toZFCodeA (substA x w φ)) (mZfAll x (toZFCodeA (substA x w φ)))) :=
    mzf_vacuous x (substA x w φ) hfr_sub_x
  have hleib1 :
    MZFProvable (mZfImp (mZfEq x w) (mZfImp (toZFCodeA φ) (toZFCodeA (substA x w φ)))) := by
    have hl :=
      mzf_leibniz (noCapA_of_hasBound_zero (x := x) hbx) (noCapA_of_hasBound_zero (x := x) hbw)
    rwa [substA_self] at hl
  have h1 : MZFProvable (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x w φ))) :=
    mzf_tr (mzf_ex_of_leibniz_x hleib1) (mzf_ex_all_elim hvac_x)
  have h2 :
    MZFProvable (mZfImp (mZfEq w y) (mZfImp (toZFCodeA (substA x w φ)) (toZFCodeA
    (substA x y φ)))) := by
    have hl := mzf_leibniz (noCapA_self w (substA x w φ))
      (noCapA_of_hasBound_zero (x := w) (by rw [hasBoundA_substA]; exact hby))
    rwa [substA_self, substA_cancel huw] at hl
  have h12 :
    MZFProvable (mZfImp (mZfEq w y) (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))) :=
    mzf_tr h2 (mzf_mp (mzf_b1 (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x w φ))
      (toZFCodeA (substA x y φ))) h1)
  have hfr_all : hasFreeA w (fAllA x φ) = 0 := by
    rw [hasFreeA_all, bAndA_zero_iff]; exact Or.inr hfrw
  have hfr_xy : hasFreeA w (substA x y φ) = 0 := by
    rw [hasFreeA_substA_ne hwx.symm hwy]
    exact hfrw
  have hvac_goal : MZFProvable (mZfImp (toZFCodeA (fImpA (fAllA x φ) (substA x y φ)))
      (mZfAll w (toZFCodeA (fImpA (fAllA x φ) (substA x y φ))))) :=
    mzf_vacuous w _ (by rw [hasFreeA_imp, bOrA_zero_iff]; exact ⟨hfr_all, hfr_xy⟩)
  rw [toZFCodeA_imp, toZFCodeA_all] at hvac_goal
  have hswap : MZFProvable (mZfImp (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))
      (mZfAll w (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ))))) := hvac_goal
  have hcont : MZFProvable (mZfImp (mZfAll w (mZfImp (mZfEq w y)
        (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA (substA x y φ)))))
      (mZfImp (mZfEx w (mZfEq w y)) (mZfEx w (mZfImp (mZfAll x (toZFCodeA φ)) (toZFCodeA
        (substA x y φ)))))) :=
    mzf_tr (mzf_tr (mzf_gen_imp w (mzf_contra_thm (mZfEq w y) _)) (mzf_b4 w _ _))
      (mzf_contra_thm _ _)
  have hb7 : MZFProvable (mZfEx w (mZfEq w y)) :=
    mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, y,
      rfl⟩)))))))))
  exact mzf_mp (mzf_tr (mzf_mp hcont (mzf_gen w h12)) (mzf_ex_all_elim hswap)) hb7

end Quantifiers2

end OpenTuring.Theory.ZF.ORear.Internal
