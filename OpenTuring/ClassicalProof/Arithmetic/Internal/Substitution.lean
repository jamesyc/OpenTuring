/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaStep

/-! Capture-sensitive substitution and variable renaming on internal codes. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

section SubstAndRename

variable {M : Type*} [PAStructure M] [PAModel M]

def substStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = c) ∨
  (fTagA c = 1 ∧ res = fEqA
    (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
    (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)) ∨
  (fTagA c = 2 ∧ res = fMemA
    (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
    (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)) ∨
  (fTagA c = 3 ∧ res = fPredA (fArg1A c) (fListSubstA (mUnpair arg).1 (mUnpair arg).2 (fArg2A c))) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ (
    (fArg1A c = (mUnpair arg).1 ∧ res = c) ∨
    (fArg1A c ≠ (mUnpair arg).1 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
      res = fAllA (fArg1A c) r₁)))

theorem substStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : substStep L₁ c arg res) : substStep L₂ c arg res := by
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, hb | ⟨hne, r₁, hr₁, rfl⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁,
      hm _ _ _ hlt.2 hr₂, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, Or.inl hb⟩))))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, Or.inr ⟨hne, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩⟩))))

theorem substStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : substStep L₁ c arg r₁) (h2 : substStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a1, b1, ha1, hb1, rfl⟩ | ⟨ht1, ⟨he1, rfl⟩ | ⟨hne1, a1, ha1, rfl⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 1 0 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 2 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 3 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · rfl
    · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (fTag_absurd' 4 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.1 ha1 ha2, hd _ _ _ _ hlt.2 hb1 hb2]
    · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, ⟨he2, rfl⟩ | ⟨hne2,
      _⟩⟩
    · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · rfl
    · exact absurd he1 hne2
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, ⟨he2, _⟩ | ⟨_, a2,
      ha2, rfl⟩⟩
    · exact False.elim (fTag_absurd' 5 0 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_zero] using ht2))
    · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_one] using ht2))
    · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using ht1)
        (by simpa only [Nat.cast_ofNat] using ht2))
    · exact absurd he2 hne1
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht1))
      rw [hd _ _ _ _ hlt.2 ha1 ha2]

noncomputable def substSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := substStep
  mono := substStep_mono
  det := substStep_det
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
    have hr1 := paFun_ite (paDef_eq ha1 hx) hy ha1
    have hr2 := paFun_ite (paDef_eq ha2 hx) hy ha2
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr hfc)
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1)) (paDef_eq hfr (paFun_fEqA hr1 hr2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2)) (paDef_eq hfr (paFun_fMemA hr1 hr2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_eq hfr (paFun_fPredA ha1 (paFun_fListSubstA hx hy ha2)))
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
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_or
        (paDef_and (paDef_eq ha1 hx) (paDef_eq hfr hfc))
        (paDef_and (paDef_not (paDef_eq ha1 hx))
          (paDef_ex (paDef_and
            (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
              (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
              (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
            (paDef_eq (paFun_weaken hfr)
              (paFun_fAllA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg c (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fEqA
        (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
        (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fMemA
        (if fArg1A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg1A c)
        (if fArg2A c = (mUnpair arg).1 then (mUnpair arg).2 else fArg2A c)
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r
          (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · let r := fPredA (fArg1A c) (fListSubstA (mUnpair arg).1 (mUnpair arg).2 (fArg2A c))
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := substStep) substStep_mono c arg r
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := substStep) substStep_mono ht1 hl1 ht2 hl2 c arg (fImpA r1 r2)
          hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · by_cases heq : fArg1A c = (mUnpair arg).1
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := substStep) substStep_mono c arg c
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, Or.inl ⟨heq, rfl⟩⟩)))))
        exact ⟨n, a, d, res, htr, hb⟩
      · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
          (fun hz ↦
            fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
            (by simpa only [Nat.cast_ofNat] using ht))
        obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := substStep) substStep_mono ht1 hl1 c arg (fAllA (fArg1A c) r1)
            hlt.2 (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, Or.inr ⟨heq, r1, l1,
              rfl⟩⟩)))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- Internal capture-avoiding variable substitution `φ[x := y]`. -/
noncomputable def substA (x y φ : PAM M) : PAM M :=
  (substSpec M).eval φ (mPair x y)

theorem paFun_substA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ substA (fx xs) (fy xs) (fφ xs)) :=
  (substSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem substA_of_fTag_zero {x y φ : PAM M} (hz : fTagA φ = 0) : substA x y φ = φ := by
  have h := (substSpec M).spec φ (mPair x y)
  unfold substA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_bot (x y : PAM M) : substA x y (fBotA M) = fBotA M :=
  substA_of_fTag_zero fTagA_zero

@[simp] theorem substA_eq (x y a b : PAM M) :
    substA x y (fEqA a b) = fEqA (if a = x then y else a) (if b = x then y else b) := by
  have h := (substSpec M).spec (fEqA a b) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq a b))
  · simp only [fArg1A_eq, fArg2A_eq, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq a b)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_mem (x y a b : PAM M) :
    substA x y (fMemA a b) = fMemA (if a = x then y else a) (if b = x then y else b) := by
  have h := (substSpec M).spec (fMemA a b) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem a b))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_one] using ht))
  · simp only [fArg1A_mem, fArg2A_mem, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem a b)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_pred (x y i xs : PAM M) :
    substA x y (fPredA i xs) = fPredA i (fListSubstA x y xs) := by
  have h := (substSpec M).spec (fPredA i xs) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · simp only [fArg1A_pred, fArg2A_pred, mUnpair_mPair] at hr; exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_imp (x y φ ψ : PAM M) :
    substA x y (fImpA φ ψ) = fImpA (substA x y φ) (substA x y ψ) := by
  have h := (substSpec M).spec (fImpA φ ψ) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
    _⟩
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ))
  · exact False.elim (fTag_absurd' 4 1 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 4 2 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem substA_all (x y z φ : PAM M) :
    substA x y (fAllA z φ) = if z = x then fAllA z φ else fAllA z (substA x y φ) := by
  have h := (substSpec M).spec (fAllA z φ) (mPair x y)
  unfold substA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, ⟨heq, hr⟩ | ⟨hne, r1,
    ⟨_, hr1⟩, hr⟩⟩
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all z φ))
  · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all z φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_all, mUnpair_mPair] at heq
    dsimp only at heq
    rw [ite_eq_left heq, hr]
  · rw [fArg1A_all, mUnpair_mPair] at hne; rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr
    simp [hne, hr, hr1]

theorem substA_self (x φ : PAM M) : substA x x φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ : PAM M, substA x₀ x₀ φ₀ = φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ substA (xs 1) (xs 1) (xs 0) = xs 0) :=
      paDef_eq (paFun_substA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_proj 0)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ ↦ ?_) φ x
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · conv_lhs => rw [h, substA_eq]
    have h1 : (if fArg1A c = x₀ then x₀ else fArg1A c) = fArg1A c := by
      split_ifs with ha <;> [exact ha.symm; rfl]
    have h2 : (if fArg2A c = x₀ then x₀ else fArg2A c) = fArg2A c := by
      split_ifs with hb <;> [exact hb.symm; rfl]
    rw [h1, h2, ← h]
  · conv_lhs => rw [h, substA_mem]
    have h1 : (if fArg1A c = x₀ then x₀ else fArg1A c) = fArg1A c := by
      split_ifs with ha <;> [exact ha.symm; rfl]
    have h2 : (if fArg2A c = x₀ then x₀ else fArg2A c) = fArg2A c := by
      split_ifs with hb <;> [exact hb.symm; rfl]
    rw [h1, h2, ← h]
  · rw [h, substA_pred, fListSubstA_self]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀, ih _ hlt₂ x₀, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    split_ifs <;> [exact h.symm; rw [ih _ hlt₂ x₀, ← h]]

theorem substA_noop {x y φ : PAM M} (hf : hasFreeA x φ = 0) : substA x y φ = φ := by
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
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfr ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact substA_of_fTag_zero hz
  · rw [h, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, substA_eq, ite_eq_right hfr.1.symm, ite_eq_right hfr.2.symm]
  · rw [h, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hfr
    rw [h, substA_mem, ite_eq_right hfr.1.symm, ite_eq_right hfr.2.symm]
  · rw [h, hasFreeA_pred] at hfr
    rw [h, substA_pred, fListSubstA_noop hfr]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfr
    conv_lhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ hfr.1, ih _ hlt₂ x₀ y₀ hfr.2, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff] at hfr
    conv_lhs => rw [h, substA_all]
    by_cases heq : fArg1A c = x₀
    · rw [ite_eq_left heq, ← h]
    · have hf2 : hasFreeA x₀ (fArg2A c) = 0 := by
        rcases hfr with hbad | hok
        · exact absurd ((bEqA_zero_iff _ _).mpr (Ne.symm heq)) hbad
        · exact hok
      rw [ite_eq_right heq, ih _ hlt₂ x₀ y₀ hf2, ← h]

theorem hasBoundA_substA (v x y φ : PAM M) :
    hasBoundA v (substA x y φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M,
      hasBoundA v₀ (substA x₀ y₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        hasBoundA (xs 1) (substA (xs 2) (xs 3) (xs 0)) = hasBoundA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_proj 1) (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ x₀ y₀ ↦ ?_) φ v x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, hasBoundA_eq, hasBoundA_eq]
  · rw [h, substA_mem, hasBoundA_mem, hasBoundA_mem]
  · rw [h, substA_pred, hasBoundA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ v₀ x₀ y₀, ih _ hlt₂ v₀ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, hasBoundA_all]
    split_ifs with heq
    · rw [hasBoundA_all]
    · rw [hasBoundA_all, ih _ hlt₂ v₀ x₀ y₀]

theorem hasFreeA_substA_self {x y φ : PAM M} (hxy : x ≠ y) (hby : hasBoundA y φ = 0) :
    hasFreeA x (substA x y φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ → hasBoundA y₀ φ₀ = 0 →
      hasFreeA x₀ (substA x₀ y₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasBoundA (xs 2) (xs 0) = 0 →
        hasFreeA (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1)
            (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hne hb ↦ ?_) φ x y hxy hby
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_mem, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_pred, hasFreeA_pred]; exact fListHasA_fListSubstA_self hne
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hb
    rw [h, substA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ x₀ y₀ hne hb.1, ih _ hlt₂ x₀ y₀ hne hb.2⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hb
    rw [h, substA_all]
    split_ifs with heq
    · rw [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
      exact Or.inl (by rw [heq, (bEqA_eq_one_iff x₀ x₀).mpr rfl]; exact one_ne_zero_pam)
    · rw [hasFreeA_all, bAndA_zero_iff]
      exact Or.inr (ih _ hlt₂ x₀ y₀ hne hb.2)

theorem hasFreeA_substA_ne {v x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    hasFreeA v (substA x y φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M, v₀ ≠ x₀ → v₀ ≠ y₀ →
      hasFreeA v₀ (substA x₀ y₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        xs 1 ≠ xs 2 → xs 1 ≠ xs 3 →
        hasFreeA (xs 1) (substA (xs 2) (xs 3) (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1)
            (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
            (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ x₀ y₀ h1 h2 ↦ ?_) φ v x y hvx hvy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, hasFreeA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [bEqA, h1, h2, ha, hb]
  · rw [h, substA_mem, hasFreeA_mem, hasFreeA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [bEqA, h1, h2, ha, hb]
  · rw [h, substA_pred, hasFreeA_pred, hasFreeA_pred]
    exact fListHasA_fListSubstA_ne h1 h2
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀ x₀ y₀ h1 h2, ih _ hlt₂ v₀ x₀ y₀ h1 h2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, hasFreeA_all]
    split_ifs with heq
    · rw [hasFreeA_all]
    · rw [hasFreeA_all, ih _ hlt₂ v₀ x₀ y₀ h1 h2]

theorem usesVarA_substA_self {x y φ : PAM M} (hxy : x ≠ y) (hbx : hasBoundA x φ = 0) :
    usesVarA x (substA x y φ) = 0 := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
  refine ⟨?_, by rw [hasBoundA_substA]; exact hbx⟩
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ →
      hasFreeA x₀ (substA x₀ y₀ φ₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → hasFreeA (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq (paFun_hasFreeA (paFun_proj 1)
          (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hne ↦ ?_) φ x y hxy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · rw [h, substA_eq, hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_mem, hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    constructor <;> [split_ifs with h1 <;> [exact hne; exact Ne.symm h1];
      split_ifs with h2 <;> [exact hne; exact Ne.symm h2]]
  · rw [h, substA_pred, hasFreeA_pred]; exact fListHasA_fListSubstA_self hne
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, substA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt₁ x₀ y₀ hne, ih _ hlt₂ x₀ y₀ hne⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, substA_all]
    split_ifs with heq
    · rw [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff]
      exact Or.inl (by rw [heq, (bEqA_eq_one_iff x₀ x₀).mpr rfl]; exact one_ne_zero_pam)
    · rw [hasFreeA_all, bAndA_zero_iff]
      exact Or.inr (ih _ hlt₂ x₀ y₀ hne)

theorem usesVarA_substA_ne {v x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    usesVarA v (substA x y φ) = usesVarA v φ := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, usesVarA_eq_bOrA_hasFreeA_hasBoundA,
    hasFreeA_substA_ne hvx hvy, hasBoundA_substA]

theorem substA_cancel {x y z φ : PAM M} (huy : usesVarA y φ = 0) :
    substA y z (substA x y φ) = substA x z φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M, usesVarA y₀ φ₀ = 0 →
      substA y₀ z₀ (substA x₀ y₀ φ₀) = substA x₀ z₀ φ₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 →
        substA (xs 2) (xs 3) (substA (xs 1) (xs 2) (xs 0)) = substA (xs 1) (xs 3) (xs 0)) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_substA (paFun_proj 2) (paFun_proj 3)
            (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ z₀ hy ↦ ?_) φ x y z huy
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hy
    rw [h, substA_eq, substA_eq, substA_eq]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [ha, hb, hy.1.symm, hy.2.symm]
  · rw [h, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hy
    rw [h, substA_mem, substA_mem, substA_mem]
    by_cases ha : fArg1A c = x₀ <;> by_cases hb : fArg2A c = x₀ <;>
      simp [ha, hb, hy.1.symm, hy.2.symm]
  · rw [h, usesVarA_pred] at hy
    rw [h, substA_pred, substA_pred, substA_pred, fListSubstA_cancel hy]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at hy
    conv_lhs => rw [h, substA_imp, substA_imp]
    conv_rhs => rw [h, substA_imp]
    rw [ih _ hlt₁ x₀ y₀ z₀ hy.1, ih _ hlt₂ x₀ y₀ z₀ hy.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hy
    have hyne : fArg1A c ≠ y₀ := hy.1.symm
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, substA_all]
    by_cases hx : fArg1A c = x₀
    · rw [ite_eq_left hx, substA_all, ite_eq_right hyne,
        substA_noop (hasFreeA_eq_zero_of_usesVarA hy.2),
        ite_eq_left hx]
    · rw [ite_eq_right hx, substA_all, ite_eq_right hyne, ih _ hlt₂ x₀ y₀ z₀ hy.2, ite_eq_right hx]

/-! ### Injective formula renaming (`renameA`) -/

noncomputable def renameAlgebra (M : Type*) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ a := a
  bottom c _ := c
  equality c a := fEqA (rEval a (fArg1A c)) (rEval a (fArg2A c))
  membership c a := fMemA (rEval a (fArg1A c)) (rEval a (fArg2A c))
  predicate c a := fPredA (fArg1A c) (fListRenameA a (fArg2A c))
  imp := fImpA
  quantify c a := fAllA (rEval a (fArg1A c))
  childArg_fun _ ha := ha
  bottom_fun hc _ := hc
  equality_fun hc ha := paFun_fEqA (paFun_rEval ha (paFun_fArg1A hc)) (paFun_rEval ha (paFun_fArg2A hc))
  membership_fun hc ha := paFun_fMemA (paFun_rEval ha (paFun_fArg1A hc)) (paFun_rEval ha (paFun_fArg2A hc))
  predicate_fun hc ha := paFun_fPredA (paFun_fArg1A hc) (paFun_fListRenameA ha (paFun_fArg2A hc))
  imp_fun hx hy := paFun_fImpA hx hy
  quantify_fun hc ha := paFun_fAllA (paFun_rEval ha (paFun_fArg1A hc))

noncomputable def renameSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (renameAlgebra M).toSpec

/-- Apply injective variable renaming `rEval rArg` across formula code `φ` (binders and atoms). -/
noncomputable def renameA (rArg φ : PAM M) : PAM M :=
  (renameSpec M).eval φ rArg

theorem paFun_renameA {k : ℕ} {fr fφ : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ renameA (fr xs) (fφ xs)) :=
  (renameSpec M).paFun_app hφ hr

@[simp] theorem renameA_of_fTag_zero {rArg φ : PAM M} (hz : fTagA φ = 0) :
    renameA rArg φ = φ :=
  (renameAlgebra M).eval_zero rArg hz

@[simp] theorem renameA_bot (rArg : PAM M) : renameA rArg (fBotA M) = fBotA M :=
  renameA_of_fTag_zero fTagA_zero

@[simp] theorem renameA_eq (rArg x y : PAM M) :
    renameA rArg (fEqA x y) = fEqA (rEval rArg x) (rEval rArg y) := by
  simpa only [renameAlgebra, fArg1A_eq, fArg2A_eq] using! (renameAlgebra M).eval_eq rArg x y

@[simp] theorem renameA_mem (rArg x y : PAM M) :
    renameA rArg (fMemA x y) = fMemA (rEval rArg x) (rEval rArg y) := by
  simpa only [renameAlgebra, fArg1A_mem, fArg2A_mem] using! (renameAlgebra M).eval_mem rArg x y

@[simp] theorem renameA_pred (rArg i xs : PAM M) :
    renameA rArg (fPredA i xs) = fPredA i (fListRenameA rArg xs) := by
  simpa only [renameAlgebra, fArg1A_pred, fArg2A_pred] using! (renameAlgebra M).eval_pred rArg i xs

@[simp] theorem renameA_imp (rArg φ ψ : PAM M) :
    renameA rArg (fImpA φ ψ) = fImpA (renameA rArg φ) (renameA rArg ψ) :=
  (renameAlgebra M).eval_imp rArg φ ψ

@[simp] theorem renameA_all (rArg x φ : PAM M) :
    renameA rArg (fAllA x φ) = fAllA (rEval rArg x) (renameA rArg φ) := by
  simpa only [renameAlgebra, fArg1A_all] using! (renameAlgebra M).eval_all rArg x φ

theorem renameA_zero (φ : PAM M) : renameA 0 φ = φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ renameA 0 φ₀ = φ₀) :=
    paDef_eq (paFun_renameA (paFun_const 0) (paFun_proj 0)) (paFun_proj 0)
  refine strong_ind1 hdef (fun c ih ↦ ?_) φ
  rcases fCasesA c with hz | h | h | h | h | h
  · exact renameA_of_fTag_zero hz
  · rw [h, renameA_eq, rEval_zero, rEval_zero]
  · rw [h, renameA_mem, rEval_zero, rEval_zero]
  · rw [h, renameA_pred, fListRenameA_zero_map]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp]
    rw [ih _ hlt₁, ih _ hlt₂, ← h]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, rEval_zero]
    rw [ih _ hlt₂, ← h]

theorem hasFreeA_renameA (rArg v φ : PAM M) :
    hasFreeA (rEval rArg v) (renameA rArg φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      hasFreeA (rEval r₀ v₀) (renameA r₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0)) = hasFreeA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_hasFreeA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_hasFreeA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ v₀ ↦ ?_) φ rArg v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz, hasFreeA_of_fTag_zero hz]
  · conv_lhs => rw [h, renameA_eq, hasFreeA_eq]
    conv_rhs => rw [h, hasFreeA_eq]
    simp [bEqA, (rEval_inj r₀).eq_iff]
  · conv_lhs => rw [h, renameA_mem, hasFreeA_mem]
    conv_rhs => rw [h, hasFreeA_mem]
    simp [bEqA, (rEval_inj r₀).eq_iff]
  · conv_lhs => rw [h, renameA_pred, hasFreeA_pred]
    conv_rhs => rw [h, hasFreeA_pred]
    exact fListHasA_fListRenameA r₀ v₀ _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ r₀ v₀, ih _ hlt₂ r₀ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ r₀ v₀]
    simp [bEqA, (rEval_inj r₀).eq_iff]

theorem hasBoundA_renameA (rArg v φ : PAM M) :
    hasBoundA (rEval rArg v) (renameA rArg φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      hasBoundA (rEval r₀ v₀) (renameA r₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (rEval (xs 1) (xs 2)) (renameA (xs 1) (xs 0)) = hasBoundA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_hasBoundA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ v₀ ↦ ?_) φ rArg v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz, hasBoundA_of_fTag_le_three (Or.inl hz),
      hasBoundA_of_fTag_le_three (Or.inl hz)]
  · rw [h, renameA_eq, hasBoundA_eq, hasBoundA_eq]
  · rw [h, renameA_mem, hasBoundA_mem, hasBoundA_mem]
  · rw [h, renameA_pred, hasBoundA_pred, hasBoundA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ r₀ v₀, ih _ hlt₂ r₀ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, renameA_all, hasBoundA_all]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ r₀ v₀]
    simp [bEqA, (rEval_inj r₀).eq_iff]

theorem usesVarA_renameA (rArg v φ : PAM M) :
    usesVarA (rEval rArg v) (renameA rArg φ) = usesVarA v φ := by
  rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, usesVarA_eq_bOrA_hasFreeA_hasBoundA,
    hasFreeA_renameA, hasBoundA_renameA]

theorem renameA_substA (rArg x y φ : PAM M) :
    renameA rArg (substA x y φ) = substA (rEval rArg x) (rEval rArg y) (renameA rArg φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ x₀ y₀ : PAM M,
      renameA r₀ (substA x₀ y₀ φ₀) =
        substA (rEval r₀ x₀) (rEval r₀ y₀) (renameA r₀ φ₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        renameA (xs 1) (substA (xs 2) (xs 3) (xs 0)) =
          substA (rEval (xs 1) (xs 2)) (rEval (xs 1) (xs 3)) (renameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_renameA (paFun_proj 1) (paFun_substA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_substA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_rEval (paFun_proj 1) (paFun_proj 3))
          (paFun_renameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ x₀ y₀ ↦ ?_) φ rArg x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, renameA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [h, substA_eq, renameA_eq, renameA_eq, substA_eq]
    simp [(rEval_inj r₀).eq_iff]
    split_ifs <;> rfl
  · rw [h, substA_mem, renameA_mem, renameA_mem, substA_mem]
    simp [(rEval_inj r₀).eq_iff]
    split_ifs <;> rfl
  · rw [h, substA_pred, renameA_pred, renameA_pred, substA_pred, fListRenameA_fListSubstA]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, renameA_imp]
    conv_rhs => rw [h, renameA_imp, substA_imp]
    rw [ih _ hlt₁ r₀ x₀ y₀, ih _ hlt₂ r₀ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, renameA_all, substA_all]
    by_cases heq : fArg1A c = x₀
    · have heq' : rEval r₀ (fArg1A c) = rEval r₀ x₀ := congrArg _ heq
      rw [ite_eq_left heq, renameA_all, ite_eq_left heq']
    · have hne' : rEval r₀ (fArg1A c) ≠ rEval r₀ x₀ := fun e ↦ heq ((rEval_inj r₀) e)
      rw [ite_eq_right heq, renameA_all, ite_eq_right hne', ih _ hlt₂ r₀ x₀ y₀]

end SubstAndRename

end OpenTuring.ClassicalProof.Arithmetic.Internal
