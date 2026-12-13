/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Substitution

/-! Relativization to the well-founded part and renaming of binders. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

/-! ## 3. WF Relativization (`relativizeWFA`) and Binder Renaming (`renameBindersA`, `freshAlphaA`)
-/

section RelativizeAndAlpha

variable {M : Type*} [PAStructure M] [PAModel M]

def relativizeWFStep (L : PAM M → PAM M → PAM M → Prop) (c K res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) K r₁ ∧ L (fArg2A c) K r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) K r₁ ∧
    res = fAllA (fArg1A c) (fImpA (fMemA (fArg1A c) K) r₁))

theorem relativizeWFStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c K res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : relativizeWFStep L₁ c K res) : relativizeWFStep L₂ c K res := by
  rcases h with h03 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h03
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

theorem relativizeWFStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c K r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : relativizeWFStep L₁ c K r₁) (h2 : relativizeWFStep L₂ c K r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag03_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag03_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag03_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag03_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def relativizeWFSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := relativizeWFStep
  mono := relativizeWFStep_mono
  det := relativizeWFStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfk := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr hfc)
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_weaken ha1)
            (paFun_fImpA (paFun_fMemA (paFun_weaken ha1) (paFun_weaken hfk))
              (paFun_proj (Fin.last 3)))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c K ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := relativizeWFStep) relativizeWFStep_mono c K c
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 K
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := relativizeWFStep) relativizeWFStep_mono ht1 hl1 ht2 hl2 c K
          (fImpA r1 r2) hlt.1 hlt.2 (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := relativizeWFStep) relativizeWFStep_mono ht1 hl1 c K
          (fAllA (fArg1A c) (fImpA (fMemA (fArg1A c) K) r1)) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Relativize all quantifiers in `φ` to `· ∈ K`. -/
noncomputable def relativizeWFA (K φ : PAM M) : PAM M :=
  (relativizeWFSpec M).eval φ K

theorem paFun_relativizeWFA {k : ℕ} {fK fφ : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ relativizeWFA (fK xs) (fφ xs)) :=
  (relativizeWFSpec M).paFun_app hφ hK

@[simp] theorem relativizeWFA_of_fTag_le_three {K φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    relativizeWFA K φ = φ := by
  have h := (relativizeWFSpec M).spec φ K
  unfold relativizeWFA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem relativizeWFA_bot (K : PAM M) : relativizeWFA K (fBotA M) = fBotA M :=
  relativizeWFA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem relativizeWFA_eq (K x y : PAM M) : relativizeWFA K (fEqA x y) = fEqA x y :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem relativizeWFA_mem (K x y : PAM M) : relativizeWFA K (fMemA x y) = fMemA x y :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y))))

@[simp] theorem relativizeWFA_pred (K i xs : PAM M) : relativizeWFA K (fPredA i xs) = fPredA i xs :=
  relativizeWFA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs))))

@[simp] theorem relativizeWFA_imp (K φ ψ : PAM M) :
    relativizeWFA K (fImpA φ ψ) = fImpA (relativizeWFA K φ) (relativizeWFA K ψ) := by
  have h := (relativizeWFSpec M).spec (fImpA φ ψ) K
  unfold relativizeWFA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem relativizeWFA_all (K x φ : PAM M) :
    relativizeWFA K (fAllA x φ) = fAllA x (fImpA (fMemA x K) (relativizeWFA K φ)) := by
  have h := (relativizeWFSpec M).spec (fAllA x φ) K
  unfold relativizeWFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

theorem hasBoundA_relativizeWFA (v K φ : PAM M) :
    hasBoundA v (relativizeWFA K φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ K₀ : PAM M,
      hasBoundA v₀ (relativizeWFA K₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 1) (relativizeWFA (xs 2) (xs 0)) = hasBoundA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ K₀ ↦ ?_) φ v K
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ v₀ K₀, ih _ hlt₂ v₀ K₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, hasBoundA_all, hasBoundA_imp, hasBoundA_mem]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ v₀ K₀]
    by_cases hv : v₀ = fArg1A c <;>
    · rcases hasBoundA_bit v₀ (fArg2A c) with hb | hb <;>
        simp [bEqA, bOrA, hv, hb, one_ne_zero_pam]

theorem hasFreeA_relativizeWFA_ne {v K φ : PAM M} (hv : v ≠ K) :
    hasFreeA v (relativizeWFA K φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ K₀ : PAM M, v₀ ≠ K₀ →
      hasFreeA v₀ (relativizeWFA K₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasFreeA (xs 1) (relativizeWFA (xs 2) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq
          (paFun_hasFreeA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
          (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ K₀ hne ↦ ?_) φ v K hv
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ K₀ hne, ih _ hlt₂ v₀ K₀ hne]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, hasFreeA_all, hasFreeA_imp, hasFreeA_mem]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ v₀ K₀ hne]
    by_cases heq : v₀ = fArg1A c <;>
    · rcases hasFreeA_bit v₀ (fArg2A c) with hf | hf <;>
        simp [bEqA, bNotA, bAndA, bOrA, heq, hne, hf, one_ne_zero_pam]

theorem renameA_relativizeWFA (rArg K φ : PAM M) :
    renameA rArg (relativizeWFA K φ) = relativizeWFA (rEval rArg K) (renameA rArg φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ K₀ : PAM M,
      renameA r₀ (relativizeWFA K₀ φ₀) = relativizeWFA (rEval r₀ K₀) (renameA r₀ φ₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        renameA (xs 1) (relativizeWFA (xs 2) (xs 0)) =
          relativizeWFA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_renameA (paFun_proj 1) (paFun_relativizeWFA (paFun_proj 2) (paFun_proj 0)))
        (paFun_relativizeWFA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun K₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ K₀ ↦ ?_) φ rArg K
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relativizeWFA_of_fTag_le_three (Or.inl hz), renameA_of_fTag_zero hz,
      relativizeWFA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relativizeWFA_eq, renameA_eq, relativizeWFA_eq]
  · rw [h, relativizeWFA_mem, renameA_mem, relativizeWFA_mem]
  · rw [h, relativizeWFA_pred, renameA_pred, relativizeWFA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_imp, renameA_imp]
    conv_rhs => rw [h, renameA_imp, relativizeWFA_imp]
    rw [ih _ hlt₁ r₀ K₀, ih _ hlt₂ r₀ K₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relativizeWFA_all, renameA_all, renameA_imp, renameA_mem]
    conv_rhs => rw [h, renameA_all, relativizeWFA_all]
    rw [ih _ hlt₂ r₀ K₀]

/-! ### Alpha-renaming all binders above `B` (`renameBindersA`, `freshAlphaA`) -/

def renameBindersStep (L : PAM M → PAM M → PAM M → Prop) (c B res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = mPair B c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) B r₁ ∧ L (fArg2A c) (mUnpair r₁).1 r₂ ∧
    res = mPair (mUnpair r₂).1 (fImpA (mUnpair r₁).2 (mUnpair r₂).2)) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) B r₁ ∧
    res = mPair ((mUnpair r₁).1 + 1)
      (fAllA (mUnpair r₁).1 (substA (fArg1A c) (mUnpair r₁).1 (mUnpair r₁).2)))

theorem renameBindersStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c B res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : renameBindersStep L₁ c B res) : renameBindersStep L₂ c B res := by
  rcases h with h03 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h03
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

theorem renameBindersStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c B r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : renameBindersStep L₁ c B r₁) (h2 : renameBindersStep L₂ c B r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, a1, ha1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (tag03_disj' ht1 4 (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (tag03_disj' ht1 5 (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (tag03_disj' ht2 4 (by simpa only [Nat.cast_ofNat] using ht1))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      have ha : a1 = a2 := hd _ _ _ _ hlt.1 ha1 ha2
      subst ha
      rw [hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩
    · exact False.elim (tag03_disj' ht2 5 (by simpa only [Nat.cast_ofNat] using ht1))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def renameBindersSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := renameBindersStep
  mono := renameBindersStep_mono
  det := renameBindersStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfb := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd03 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1))
          (paDef_or (paDef_eq htag (paFun_const 2)) (paDef_eq htag (paFun_const 3)))))
      (paDef_eq hfr (paFun_mPair hfb hfc))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken hfb)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_mUnpair_fst (paFun_proj (Fin.last 3).castSucc)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_mPair (paFun_mUnpair_fst (paFun_proj (Fin.last 4)))
              (paFun_fImpA (paFun_mUnpair_snd (paFun_proj (Fin.last 3).castSucc))
                (paFun_mUnpair_snd (paFun_proj (Fin.last 4))))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfb) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_mPair (paFun_add (paFun_mUnpair_fst (paFun_proj (Fin.last 3))) (paFun_const 1))
            (paFun_fAllA (paFun_mUnpair_fst (paFun_proj (Fin.last 3)))
              (paFun_substA (paFun_weaken ha1) (paFun_mUnpair_fst (paFun_proj (Fin.last 3)))
                (paFun_mUnpair_snd (paFun_proj (Fin.last 3)))))))))
    exact paDef_or hd03 (paDef_or hd4 hd5)
  step_ex c B ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inl ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inr (Or.inl ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := renameBindersStep) renameBindersStep_mono c B (mPair B c)
          (Or.inl ⟨Or.inr (Or.inr (Or.inr ht)), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 B
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 (mUnpair r1).1
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := renameBindersStep) renameBindersStep_mono ht1 hl1 ht2 hl2 c B
          (mPair (mUnpair r2).1 (fImpA (mUnpair r1).2 (mUnpair r2).2)) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 B
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := renameBindersStep) renameBindersStep_mono ht1 hl1 c B
          (mPair ((mUnpair r1).1 + 1)
            (fAllA (mUnpair r1).1 (substA (fArg1A c) (mUnpair r1).1 (mUnpair r1).2))) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Pair `(B', φ')` produced by alpha-renaming all binders in `φ` using indices `[B, B')`. -/
noncomputable def renameBindersA (B φ : PAM M) : PAM M :=
  (renameBindersSpec M).eval φ B

/-- Next available fresh binder index after alpha-renaming `φ` from `B`. -/
noncomputable def freshAlphaNextA (B φ : PAM M) : PAM M :=
  (mUnpair (renameBindersA B φ)).1

/-- Alpha-equivalent copy of `φ` with all binders in `[B, freshAlphaNextA B φ)`. -/
noncomputable def freshAlphaA (B φ : PAM M) : PAM M :=
  (mUnpair (renameBindersA B φ)).2

theorem paFun_renameBindersA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ renameBindersA (fB xs) (fφ xs)) :=
  (renameBindersSpec M).paFun_app hφ hB

theorem paFun_freshAlphaNextA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freshAlphaNextA (fB xs) (fφ xs)) :=
  paFun_mUnpair_fst (paFun_renameBindersA hB hφ)

theorem paFun_freshAlphaA {k : ℕ} {fB fφ : (Fin k → PAM M) → PAM M}
    (hB : PAFunN k fB) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freshAlphaA (fB xs) (fφ xs)) :=
  paFun_mUnpair_snd (paFun_renameBindersA hB hφ)

theorem renameBindersA_of_fTag_le_three {B φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    renameBindersA B φ = mPair B φ := by
  have h := (renameBindersSpec M).spec φ B
  unfold renameBindersA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

theorem renameBindersA_imp (B φ ψ : PAM M) :
    renameBindersA B (fImpA φ ψ) =
      mPair (freshAlphaNextA (freshAlphaNextA B φ) ψ)
        (fImpA (freshAlphaA B φ) (freshAlphaA (freshAlphaNextA B φ) ψ)) := by
  have h := (renameBindersSpec M).spec (fImpA φ ψ) B
  unfold renameBindersA freshAlphaNextA freshAlphaA
  rcases h with ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2
    unfold renameBindersA
    rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

theorem renameBindersA_all (B x φ : PAM M) :
    renameBindersA B (fAllA x φ) =
      mPair (freshAlphaNextA B φ + 1)
        (fAllA (freshAlphaNextA B φ) (substA x (freshAlphaNextA B φ) (freshAlphaA B φ))) := by
  have h := (renameBindersSpec M).spec (fAllA x φ) B
  unfold renameBindersA freshAlphaNextA freshAlphaA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr
    unfold renameBindersA
    rw [hr, hr1]

@[simp] theorem freshAlphaNextA_bot (B : PAM M) : freshAlphaNextA B (fBotA M) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inl fTagA_zero), mUnpair_mPair]

@[simp] theorem freshAlphaA_bot (B : PAM M) : freshAlphaA B (fBotA M) = fBotA M := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl fTagA_zero), mUnpair_mPair]

@[simp] theorem freshAlphaNextA_eq (B x y : PAM M) : freshAlphaNextA B (fEqA x y) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y))),
    mUnpair_mPair]

@[simp] theorem freshAlphaA_eq (B x y : PAM M) : freshAlphaA B (fEqA x y) = fEqA x y := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_mem (B x y : PAM M) : freshAlphaNextA B (fMemA x y) = B := by
  simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaA_mem (B x y : PAM M) : freshAlphaA B (fMemA x y) = fMemA x y := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_pred (B i xs : PAM M) : freshAlphaNextA B (fPredA i xs) = B := by
  simp [freshAlphaNextA,
    renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs)))), mUnpair_mPair]

@[simp] theorem freshAlphaA_pred (B i xs : PAM M) : freshAlphaA B (fPredA i xs) = fPredA i xs := by
  simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs)))),
    mUnpair_mPair]

@[simp] theorem freshAlphaNextA_imp (B φ ψ : PAM M) :
    freshAlphaNextA B (fImpA φ ψ) = freshAlphaNextA (freshAlphaNextA B φ) ψ := by
  simp [freshAlphaNextA, renameBindersA_imp, mUnpair_mPair]

@[simp] theorem freshAlphaA_imp (B φ ψ : PAM M) :
    freshAlphaA B (fImpA φ ψ) = fImpA (freshAlphaA B φ) (freshAlphaA (freshAlphaNextA B φ) ψ) := by
  simp [freshAlphaA, renameBindersA_imp, mUnpair_mPair]

@[simp] theorem freshAlphaNextA_all (B x φ : PAM M) :
    freshAlphaNextA B (fAllA x φ) = freshAlphaNextA B φ + 1 := by
  simp [freshAlphaNextA, renameBindersA_all, mUnpair_mPair]

@[simp] theorem freshAlphaA_all (B x φ : PAM M) :
    freshAlphaA B (fAllA x φ) =
      fAllA (freshAlphaNextA B φ) (substA x (freshAlphaNextA B φ) (freshAlphaA B φ)) := by
  simp [freshAlphaA, renameBindersA_all, mUnpair_mPair]

theorem le_freshAlphaNextA (B φ : PAM M) : B ≤ freshAlphaNextA B φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, B₀ ≤ freshAlphaNextA B₀ φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ xs 1 ≤ freshAlphaNextA (xs 1) (xs 0)) :=
      paDef_le (paFun_proj 1) (paFun_freshAlphaNextA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ ↦ ?_) φ B
  rcases fCasesA c with hz | h | h | h | h | h
  · simp [freshAlphaNextA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
  · rw [h, freshAlphaNextA_eq]
  · rw [h, freshAlphaNextA_mem]
  · rw [h, freshAlphaNextA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_imp]
    exact le_trans (ih _ hlt₁ B₀) (ih _ hlt₂ _)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_all]
    exact le_trans (ih _ hlt₂ B₀) (le_of_lt (lt_succ_self_pam _))

theorem hasBoundA_freshAlphaA_lt {v B φ : PAM M} (hv : v < B) :
    hasBoundA v (freshAlphaA B φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, v₀ < B₀ →
      hasBoundA v₀ (freshAlphaA B₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 < xs 2 → hasBoundA (xs 1) (freshAlphaA (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 2))
        (paDef_eq (paFun_hasBoundA (paFun_proj 1)
          (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hlt ↦ ?_) φ v B hv
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa, hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, freshAlphaA_eq, hasBoundA_eq]
  · rw [h, freshAlphaA_mem, hasBoundA_mem]
  · rw [h, freshAlphaA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaA_imp, hasBoundA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ v₀ B₀ hlt, ih _ hlt₂ v₀ _ (lt_of_lt_of_le hlt (le_freshAlphaNextA B₀ _))⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaA_all, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    exact ⟨ne_of_lt (lt_of_lt_of_le hlt (le_freshAlphaNextA B₀ _)), ih _ hlt₂ v₀ B₀ hlt⟩

theorem hasBoundA_freshAlphaA_ge {v B φ : PAM M} (hv : freshAlphaNextA B φ ≤ v) :
    hasBoundA v (freshAlphaA B φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, freshAlphaNextA B₀ φ₀ ≤ v₀ →
      hasBoundA v₀ (freshAlphaA B₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshAlphaNextA (xs 2) (xs 0) ≤ xs 1 →
        hasBoundA (xs 1) (freshAlphaA (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_le (paFun_freshAlphaNextA (paFun_proj 2) (paFun_proj 0)) (paFun_proj 1))
        (paDef_eq (paFun_hasBoundA (paFun_proj 1)
          (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hge ↦ ?_) φ v B hv
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa, hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, freshAlphaA_eq, hasBoundA_eq]
  · rw [h, freshAlphaA_mem, hasBoundA_mem]
  · rw [h, freshAlphaA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_imp] at hge
    rw [h, freshAlphaA_imp, hasBoundA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ v₀ B₀ (le_trans (le_freshAlphaNextA _ _) hge), ih _ hlt₂ v₀ _ hge⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshAlphaNextA_all] at hge
    rw [h, freshAlphaA_all, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff, hasBoundA_substA]
    have hlt_v : freshAlphaNextA B₀ (fArg2A c) < v₀ := lt_of_lt_of_le (lt_succ_self_pam _) hge
    exact ⟨ne_of_gt hlt_v, ih _ hlt₂ v₀ B₀ (le_of_lt hlt_v)⟩

theorem hasFreeA_freshAlphaA {v B φ : PAM M} (hB : freshVarA φ ≤ B) :
    hasFreeA v (freshAlphaA B φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ B₀ : PAM M, freshVarA φ₀ ≤ B₀ →
      hasFreeA v₀ (freshAlphaA B₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshVarA (xs 0) ≤ xs 2 →
        hasFreeA (xs 1) (freshAlphaA (xs 2) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 2))
        (paDef_eq
          (paFun_hasFreeA (paFun_proj 1) (paFun_freshAlphaA (paFun_proj 2) (paFun_proj 0)))
          (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ B₀ hle ↦ ?_) φ v B hB
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]
  · rw [h, freshAlphaA_eq]
  · rw [h, freshAlphaA_mem]
  · rw [h, freshAlphaA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    conv_lhs => rw [h, freshAlphaA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ B₀ hle.1, ih _ hlt₂ v₀ _ (le_trans hle.2 (le_freshAlphaNextA B₀ _))]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    have hxb : fArg1A c < freshAlphaNextA B₀ (fArg2A c) :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_succ_self_pam _) hle.1) (le_freshAlphaNextA B₀ _)
    have hx_ne : fArg1A c ≠ freshAlphaNextA B₀ (fArg2A c) := ne_of_lt hxb
    have hfr_sub : hasFreeA (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c)) = 0 := by
      rw [ih _ hlt₂ _ B₀ hle.2]
      exact hasFreeA_eq_zero_of_ge (le_trans hle.2 (le_freshAlphaNextA B₀ _))
    conv_lhs => rw [h, freshAlphaA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    by_cases hvB : v₀ = freshAlphaNextA B₀ (fArg2A c)
    · have hvx : v₀ ≠ fArg1A c := by rw [hvB]; exact hx_ne.symm
      have hv_orig : hasFreeA v₀ (fArg2A c) = 0 := by
        rw [hvB]; exact hasFreeA_eq_zero_of_ge (le_trans hle.2 (le_freshAlphaNextA B₀ _))
      rw [hvB] at hv_orig
      simp [bEqA, bNotA, bAndA, hvB, hv_orig, one_ne_zero_pam]
    · by_cases hvx : v₀ = fArg1A c
      · have hzero : hasFreeA (fArg1A c)
            (substA (fArg1A c) (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c))) = 0 :=
          hasFreeA_substA_self hx_ne (hasBoundA_freshAlphaA_ge le_rfl)
        rw [hvx, hzero]
        simp [bEqA, bNotA, bAndA, hvx ▸ hvB, one_ne_zero_pam]
      · have hkeep : hasFreeA v₀
            (substA (fArg1A c) (freshAlphaNextA B₀ (fArg2A c)) (freshAlphaA B₀ (fArg2A c))) =
            hasFreeA v₀ (freshAlphaA B₀ (fArg2A c)) :=
          hasFreeA_substA_ne hvx hvB
        rw [hkeep, ih _ hlt₂ v₀ B₀ hle.2]
        simp [bEqA, bNotA, bAndA, hvB, hvx, one_ne_zero_pam]

theorem usesVarA_freshAlphaA_ge {v B φ : PAM M} (hB : freshVarA φ ≤ B)
    (hv : freshAlphaNextA B φ ≤ v) : usesVarA v (freshAlphaA B φ) = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
  refine ⟨?_, hasBoundA_freshAlphaA_ge hv⟩
  rw [hasFreeA_freshAlphaA hB]
  exact hasFreeA_eq_zero_of_ge (le_trans hB (le_trans (le_freshAlphaNextA B φ) hv))

end RelativizeAndAlpha

end OpenTuring.ClassicalProof.Arithmetic.Internal
