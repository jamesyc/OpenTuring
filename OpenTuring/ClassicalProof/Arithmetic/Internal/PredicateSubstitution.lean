/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.SimultaneousSubstitution

/-! Instantiate predicate atoms and discharge equality obligations. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

section InstPredA

variable {M : Type} [PAStructure M] [PAModel M]

def instPredStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  let pIdx := (mUnpair (mUnpair arg).1).1
  let d := (mUnpair (mUnpair (mUnpair arg).1).2).1
  let h := (mUnpair (mUnpair (mUnpair arg).1).2).2
  let tmpl := (mUnpair arg).2
  (fTagA c = 0 ∧ res = fBotA M) ∨
  (fTagA c = 1 ∧ res = fEqA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 2 ∧ res = fMemA (fArg1A c) (fArg2A c)) ∨
  (fTagA c = 3 ∧ res = if fArg1A c = pIdx then
    subst2A d h (fListGetA (fArg2A c) 0) (fListGetA (fArg2A c) 1) tmpl else c) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧ res = fAllA (fArg1A c) r₁)

theorem instPredStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : instPredStep L₁ c arg res) : instPredStep L₂ c arg res := by
  dsimp only [instPredStep] at h ⊢
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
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
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩))))

theorem instPredStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : instPredStep L₁ c arg r₁) (h2 : instPredStep L₂ c arg r₂) : r₁ = r₂ := by
  dsimp only [instPredStep] at h1 h2
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ |
      ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | (exfalso; have heq := ht1.symm.trans ht2;
     first
     | exact pne01 heq | exact pne01 heq.symm | exact pne02 heq | exact pne02 heq.symm
     | exact pne03 heq | exact pne03 heq.symm | exact pne04 heq | exact pne04 heq.symm
     | exact pne05 heq | exact pne05 heq.symm | exact pne12 heq | exact pne12 heq.symm
     | exact pne13 heq | exact pne13 heq.symm | exact pne14 heq | exact pne14 heq.symm
     | exact pne15 heq | exact pne15 heq.symm | exact pne23 heq | exact pne23 heq.symm
     | exact pne24 heq | exact pne24 heq.symm | exact pne25 heq | exact pne25 heq.symm
     | exact pne34 heq | exact pne34 heq.symm | exact pne35 heq | exact pne35 heq.symm
     | exact pne45 heq | exact pne45 heq.symm)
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

noncomputable def instPredSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := instPredStep
  mono := instPredStep_mono
  det := instPredStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hpIdx := paFun_mUnpair_fst (paFun_mUnpair_fst hfa)
    have hd := paFun_mUnpair_fst (paFun_mUnpair_snd (paFun_mUnpair_fst hfa))
    have hh := paFun_mUnpair_snd (paFun_mUnpair_snd (paFun_mUnpair_fst hfa))
    have htmpl := paFun_mUnpair_snd hfa
    have hsub2 := paFun_subst2A hd hh
      (paFun_fListGetA ha2 (paFun_const 0)) (paFun_fListGetA ha2 (paFun_const 1)) htmpl
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1))
      (paDef_eq hfr (paFun_fEqA ha1 ha2))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2))
      (paDef_eq hfr (paFun_fMemA ha1 ha2))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_or
        (paDef_and (paDef_eq ha1 hpIdx) (paDef_eq hfr hsub2))
        (paDef_and (paDef_not (paDef_eq ha1 hpIdx)) (paDef_eq hfr hfc)))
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
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fAllA (paFun_weaken ha1) (paFun_proj (Fin.last 3))))))
    refine paDefN_congr (fun xs ↦ ?_)
      (paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5)))))
    dsimp only [instPredStep]
    refine or_congr_right (or_congr_right (or_congr_right (or_congr_left ?_)))
    refine and_congr_right fun _ ↦ ?_
    split_ifs with he
    · constructor
      · rintro (⟨_, hr⟩ | ⟨hne, _⟩) <;> [exact hr; exact absurd he hne]
      · intro hr; exact Or.inl ⟨he, hr⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, hr⟩) <;> [exact absurd heq he; exact hr]
      · intro hr; exact Or.inr ⟨he, hr⟩
  step_ex c arg ih := by
    let pIdx := (mUnpair (mUnpair arg).1).1
    let d := (mUnpair (mUnpair (mUnpair arg).1).2).1
    let h := (mUnpair (mUnpair (mUnpair arg).1).2).2
    let tmpl := (mUnpair arg).2
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg (fBotA M) (Or.inl ⟨ht,
          rfl⟩)
      exact ⟨n, a, d', res, htr, hb⟩
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg
          (fEqA (fArg1A c) (fArg2A c)) (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d', res, htr, hb⟩
    · obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg
          (fMemA (fArg1A c) (fArg2A c)) (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d', res, htr, hb⟩
    · let val := if fArg1A c = pIdx then
        subst2A d h (fListGetA (fArg2A c) 0) (fListGetA (fArg2A c) 1) tmpl else c
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := instPredStep) instPredStep_mono c arg val
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d', res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := instPredStep) instPredStep_mono ht1 hl1 ht2 hl2 c arg
          (fImpA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d', res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d', res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := instPredStep) instPredStep_mono ht1 hl1 c arg
          (fAllA (fArg1A c) r1) hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d', res, htr, hb⟩

/-- Instantiate predicate atom `fPredA pIdx xs` with `subst2A d h (fListGetA xs 0) (fListGetA xs 1)
tmpl`. -/
noncomputable def instPredA (pIdx d h tmpl φ : PAM M) : PAM M :=
  (instPredSpec M).eval φ (mPair (mPair pIdx (mPair d h)) tmpl)

theorem paFun_instPredA {k : ℕ} {fp fd fh ftmpl fφ : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hd : PAFunN k fd) (hh : PAFunN k fh) (htmpl : PAFunN k ftmpl)
    (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ instPredA (fp xs) (fd xs) (fh xs) (ftmpl xs) (fφ xs)) :=
  (instPredSpec M).paFun_app hφ (paFun_mPair (paFun_mPair hp (paFun_mPair hd hh)) htmpl)

@[simp] theorem instPredA_of_fTag_zero {pIdx d h tmpl φ : PAM M} (hz : fTagA φ = 0) :
    instPredA pIdx d h tmpl φ = fBotA M := by
  have hs := (instPredSpec M).spec φ (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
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

@[simp] theorem instPredA_bot (pIdx d h tmpl : PAM M) :
    instPredA pIdx d h tmpl (fBotA M) = fBotA M :=
  instPredA_of_fTag_zero fTagA_zero

@[simp] theorem instPredA_eq (pIdx d h tmpl x y : PAM M) :
    instPredA pIdx d h tmpl (fEqA x y) = fEqA x y := by
  have hs := (instPredSpec M).spec (fEqA x y) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 1 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_one] using fTagA_eq x y))
  · rw [fArg1A_eq, fArg2A_eq] at hr; exact hr
  · exact False.elim (fTag_absurd' 1 2 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_mem (pIdx d h tmpl x y : PAM M) :
    instPredA pIdx d h tmpl (fMemA x y) = fMemA x y := by
  have hs := (instPredSpec M).spec (fMemA x y) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 2 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_mem x y))
  · exact False.elim (fTag_absurd' 2 1 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_one] using ht))
  · rw [fArg1A_mem, fArg2A_mem] at hr; exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_pred (pIdx d h tmpl i xs : PAM M) :
    instPredA pIdx d h tmpl (fPredA i xs) =
      if i = pIdx then subst2A d h (fListGetA xs 0) (fListGetA xs 1) tmpl else fPredA i xs := by
  have hs := (instPredSpec M).spec (fPredA i xs) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs))
  · exact False.elim (fTag_absurd' 3 1 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 3 2 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · simp only [mUnpair_mPair, fArg1A_pred, fArg2A_pred] at hr
    exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem instPredA_imp (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fImpA φ ψ) =
      fImpA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  have hs := (instPredSpec M).spec (fImpA φ ψ) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht,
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

@[simp] theorem instPredA_all (pIdx d h tmpl x φ : PAM M) :
    instPredA pIdx d h tmpl (fAllA x φ) = fAllA x (instPredA pIdx d h tmpl φ) := by
  have hs := (instPredSpec M).spec (fAllA x φ) (mPair (mPair pIdx (mPair d h)) tmpl)
  unfold instPredA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using ht)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x φ))
  · exact False.elim (fTag_absurd' 5 1 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_one] using ht))
  · exact False.elim (fTag_absurd' 5 2 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [fArg1A_all] at hr; rw [hr, hr1]

@[simp] theorem instPredA_neg (pIdx d h tmpl φ : PAM M) :
    instPredA pIdx d h tmpl (fNegA φ) = fNegA (instPredA pIdx d h tmpl φ) := by
  simp only [fNegA, instPredA_imp, instPredA_bot]

@[simp] theorem instPredA_and (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fAndA φ ψ) =
      fAndA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fAndA, instPredA_neg, instPredA_imp]

@[simp] theorem instPredA_or (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fOrA φ ψ) =
      fOrA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fOrA, instPredA_neg, instPredA_imp]

@[simp] theorem instPredA_iff (pIdx d h tmpl φ ψ : PAM M) :
    instPredA pIdx d h tmpl (fIffA φ ψ) =
      fIffA (instPredA pIdx d h tmpl φ) (instPredA pIdx d h tmpl ψ) := by
  simp only [fIffA, instPredA_and, instPredA_imp]

@[simp] theorem instPredA_ex (pIdx d h tmpl x φ : PAM M) :
    instPredA pIdx d h tmpl (fExA x φ) = fExA x (instPredA pIdx d h tmpl φ) := by
  simp only [fExA, instPredA_neg, instPredA_all]

theorem hasBoundA_instPredA {v pIdx d h tmpl φ : PAM M} (hbt : hasBoundA v tmpl = 0) :
    hasBoundA v (instPredA pIdx d h tmpl φ) = hasBoundA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ p₀ d₀ h₀ t₀ : PAM M,
      hasBoundA v₀ t₀ = 0 → hasBoundA v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) = hasBoundA v₀ φ₀) := by
    have hbody : PADefN 6 (fun zs : Fin 6 → PAM M ↦
        hasBoundA (zs 1) (zs 5) = 0 →
        hasBoundA (zs 1) (instPredA (zs 2) (zs 3) (zs 4) (zs 5) (zs 0)) =
          hasBoundA (zs 1) (zs 0)) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 5)) (paFun_const 0))
        (paDef_eq
          (paFun_hasBoundA (paFun_proj 1)
            (paFun_instPredA (paFun_proj 2) (paFun_proj 3) (paFun_proj 4) (paFun_proj 5)
              (paFun_proj 0)))
          (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun p ↦
      ?_) (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))
    refine forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦ forall_congr' fun d₀ ↦
      forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦ ?_
    rw [show (0 : Fin 6) =
      (((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 6) = ((((Fin.last 1).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 6) = (((Fin.last 2).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 6) = ((Fin.last 3).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 6) = (Fin.last 4).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 6) = Fin.last 5 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ p₀ d₀ h₀ t₀ hbt' ↦ ?_) φ v pIdx d h tmpl hbt
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, hasBoundA_of_fTag_le_three (Or.inl hz), hasBoundA_bot]
  · rw [heq, instPredA_eq]
  · rw [hmem, instPredA_mem]
  · rw [hpred, instPredA_pred]
    split_ifs
    · rw [hasBoundA_subst2A, hbt', hasBoundA_pred]
    · rfl
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, instPredA_imp, hasBoundA_imp, hasBoundA_imp,
      ih _ hlt1 v₀ p₀ d₀ h₀ t₀ hbt', ih _ hlt2 v₀ p₀ d₀ h₀ t₀ hbt']
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, instPredA_all, hasBoundA_all, hasBoundA_all, ih _ hlt2 v₀ p₀ d₀ h₀ t₀ hbt']

theorem fListLenA_lt_two_of_ne {xs : PAM M} (hxs : xs ≠ 0) (htl : fListTailA xs ≠ 0) :
    (0 : PAM M) < fListLenA xs ∧ (1 : PAM M) < fListLenA xs := by
  rw [fConsA_eta hxs, fListLenA_cons]
  have h0 : (0 : PAM M) < fListLenA (fListTailA xs) + 1 := by
    rw [lt_add_one_iff_le]; exact zero_le_pam _
  have hlen : (fListLenA (fListTailA xs) + 1) = (fListLenA (fListTailA (fListTailA xs)) + 1) + 1 :=
    by
    conv_lhs => rw [fConsA_eta htl, fListLenA_cons]
  have h1 : (1 : PAM M) < fListLenA (fListTailA xs) + 1 := by
    rw [hlen]
    refine lt_of_lt_of_le (lt_succ_self_pam (1 : PAM M)) ?_
    have : (1 : PAM M) + 1 = (0 + 1) + 1 := by ring
    rw [this]
    exact add_le_add_pam (add_le_add_pam (zero_le_pam _) le_rfl) le_rfl
  exact ⟨h0, h1⟩

theorem fListGetA_ne_of_fListHasA_zero {v xs : PAM M}
    (hxs : xs ≠ 0) (htl : fListTailA xs ≠ 0) (hv : fListHasA v xs = 0) :
    v ≠ fListGetA xs 0 ∧ v ≠ fListGetA xs 1 := by
  rw [fConsA_eta hxs] at hv ⊢
  rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hv
  rw [fListGetA_cons_zero, fListGetA_cons_one]
  refine ⟨hv.1, ?_⟩
  have hv2 := hv.2
  rw [fConsA_eta htl] at hv2 ⊢
  rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hv2
  rw [fListGetA_cons_zero]
  exact hv2.1

def predLenBadStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2) ∧ res = 0) ∨
  (fTagA c = 3 ∧ res = if fArg1A c = arg then
    (if fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0 then 1 else 0) else 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧ res = bOrA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧ res = r₁)

theorem predLenBadStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : predLenBadStep L₁ c arg res) : predLenBadStep L₂ c arg res := by
  rcases h with h02 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h02
  · exact Or.inr (Or.inl h3)
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁, hm _ _ _ hlt.2 hr₂, rfl⟩))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr ⟨h5, res, hm _ _ _ hlt.2 hr₁, rfl⟩))

private theorem tag02_disj {t : PAM M} (h : t = 0 ∨ t = 1 ∨ t = 2) {k : ℕ}
    (hk : t = ((k : ℕ) : PAM M)) (h3 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2) : False := by
  rcases h with rfl | rfl | rfl
  · exact h3.1 (natCast_inj_pam.mp (by simpa only [Nat.cast_zero] using hk.symm))
  · exact h3.2.1 (natCast_inj_pam.mp (by simpa only [Nat.cast_one] using hk.symm))
  · exact h3.2.2 (natCast_inj_pam.mp (by simpa only [Nat.cast_ofNat] using hk.symm))

theorem predLenBadStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : predLenBadStep L₁ c arg r₁) (h2 : predLenBadStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩
  · rfl
  · exact False.elim (tag02_disj ht1 (k := 3) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht1 (k := 4) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht1 (k := 5) (by simpa only [Nat.cast_ofNat] using ht2)
      (by decide))
  · exact False.elim (tag02_disj ht2 (k := 3) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · rfl
  · exact False.elim (pne34 (ht1.symm.trans ht2))
  · exact False.elim (pne35 (ht1.symm.trans ht2))
  · exact False.elim (tag02_disj ht2 (k := 4) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · exact False.elim (pne34 (ht2.symm.trans ht1))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1))
    rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂]
  · exact False.elim (pne45 (ht1.symm.trans ht2))
  · exact False.elim (tag02_disj ht2 (k := 5) (by simpa only [Nat.cast_ofNat] using ht1)
      (by decide))
  · exact False.elim (pne35 (ht2.symm.trans ht1))
  · exact False.elim (pne45 (ht2.symm.trans ht1))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1))
    exact hd _ _ _ _ hlt.2 ha₁ hb₁

noncomputable def predLenBadSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := predLenBadStep
  mono := predLenBadStep_mono
  det := predLenBadStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have hd02 := paDef_and
      (paDef_or (paDef_eq htag (paFun_const 0))
        (paDef_or (paDef_eq htag (paFun_const 1)) (paDef_eq htag (paFun_const 2))))
      (paDef_eq hfr (paFun_const 0))
    have hshort :=
      paDef_or (paDef_eq ha2 (paFun_const 0)) (paDef_eq (paFun_fListTailA ha2) (paFun_const 0))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3))
      (paDef_or
        (paDef_and (paDef_eq ha1 hfa)
          (paDef_or
            (paDef_and hshort (paDef_eq hfr (paFun_const 1)))
            (paDef_and (paDef_not hshort) (paDef_eq hfr (paFun_const 0)))))
        (paDef_and (paDef_not (paDef_eq ha1 hfa)) (paDef_eq hfr (paFun_const 0))))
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
            (paFun_bOrA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_or hd02 (paDef_or hd3 (paDef_or hd4 hd5)))
    dsimp only [predLenBadStep]
    refine or_congr_right (or_congr_left (and_congr_right fun _ ↦ ?_))
    split_ifs with he hs
    · constructor
      · rintro (⟨_, (⟨_, h⟩ | ⟨hns, _⟩)⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hs hns
        · exact absurd he hne
      · intro h; exact Or.inl ⟨he, Or.inl ⟨hs, h⟩⟩
    · constructor
      · rintro (⟨_, (⟨hs', _⟩ | ⟨_, h⟩)⟩ | ⟨hne, _⟩)
        · exact absurd hs' hs
        · exact h
        · exact absurd he hne
      · intro h; exact Or.inl ⟨he, Or.inr ⟨hs, h⟩⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, h⟩)
        · exact absurd heq he
        · exact h
      · intro h; exact Or.inr ⟨he, h⟩
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0 (Or.inl ⟨Or.inl ht,
          rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0
          (Or.inl ⟨Or.inr (Or.inl ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg 0
          (Or.inl ⟨Or.inr (Or.inr ht), rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · let val : PAM M := if fArg1A c = arg then
        (if fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0 then 1 else 0) else 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := predLenBadStep) predLenBadStep_mono c arg val
          (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 arg
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := predLenBadStep) predLenBadStep_mono ht1 hl1 ht2 hl2 c arg
          (bOrA r1 r2) hlt.1 hlt.2
          (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 arg
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := predLenBadStep) predLenBadStep_mono ht1 hl1 c arg
          r1 hlt.2
          (fun _ l1 ↦ Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Returns `0` iff every `fPredA pIdx xs` subformula of `φ` has length `≥ 2` (`xs ≠ 0 ∧ fListTailA
xs ≠ 0`). -/
noncomputable def predLenBadA (pIdx φ : PAM M) : PAM M :=
  (predLenBadSpec M).eval φ pIdx

theorem paFun_predLenBadA {k : ℕ} {fp fφ : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ predLenBadA (fp xs) (fφ xs)) :=
  (predLenBadSpec M).paFun_app hφ hp

@[simp] theorem predLenBadA_of_fTag_zero {pIdx φ : PAM M} (hz : fTagA φ = 0) :
    predLenBadA pIdx φ = 0 := by
  have hs := (predLenBadSpec M).spec φ pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 0 3 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_bot (pIdx : PAM M) : predLenBadA pIdx (fBotA M) = 0 :=
  predLenBadA_of_fTag_zero fTagA_zero

@[simp] theorem predLenBadA_eq (pIdx x y : PAM M) : predLenBadA pIdx (fEqA x y) = 0 := by
  have hs := (predLenBadSpec M).spec (fEqA x y) pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 1 3 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 4 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 1 5 (by simpa only [Nat.cast_one] using fTagA_eq x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_mem (pIdx x y : PAM M) : predLenBadA pIdx (fMemA x y) = 0 := by
  have hs := (predLenBadSpec M).spec (fMemA x y) pIdx
  unfold predLenBadA
  rcases hs with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (fTag_absurd' 2 3 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 4 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 2 5 (by simpa only [Nat.cast_ofNat] using fTagA_mem x y)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_pred (pIdx i xs : PAM M) :
    predLenBadA pIdx (fPredA i xs) =
      if i = pIdx then (if xs = 0 ∨ fListTailA xs = 0 then 1 else 0) else 0 := by
  have hs := (predLenBadSpec M).spec (fPredA i xs) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (tag02_disj ht (k := 3) (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by decide))
  · simp only [fArg1A_pred, fArg2A_pred] at hr; exact hr
  · exact False.elim (fTag_absurd' 3 4 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 3 5 (by simpa only [Nat.cast_ofNat] using fTagA_pred i xs)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_imp (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fImpA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  have hs := (predLenBadSpec M).spec (fImpA φ ψ) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, r2, ⟨_, hr1⟩, ⟨_, hr2⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (tag02_disj ht (k := 4) (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by decide))
  · exact False.elim (fTag_absurd' 4 3 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg1A_imp] at hr1; rw [fArg2A_imp] at hr2; rw [hr, hr1, hr2]
  · exact False.elim (fTag_absurd' 4 5 (by simpa only [Nat.cast_ofNat] using fTagA_imp φ ψ)
      (by simpa only [Nat.cast_ofNat] using ht))

@[simp] theorem predLenBadA_all (pIdx x φ : PAM M) :
    predLenBadA pIdx (fAllA x φ) = predLenBadA pIdx φ := by
  have hs := (predLenBadSpec M).spec (fAllA x φ) pIdx
  unfold predLenBadA
  rcases hs with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r1, ⟨_, hr1⟩, hr⟩
  · exact False.elim (tag02_disj ht (k := 5) (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by decide))
  · exact False.elim (fTag_absurd' 5 3 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · exact False.elim (fTag_absurd' 5 4 (by simpa only [Nat.cast_ofNat] using fTagA_all x φ)
      (by simpa only [Nat.cast_ofNat] using ht))
  · rw [fArg2A_all] at hr1; rw [hr, hr1]

theorem predLenBadA_bit (pIdx φ : PAM M) :
    predLenBadA pIdx φ = 0 ∨ predLenBadA pIdx φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ p₀ : PAM M,
      predLenBadA p₀ φ₀ = 0 ∨ predLenBadA p₀ φ₀ = 1) := by
    have hbody : PADefN 2 (fun zs : Fin 2 → PAM M ↦
        predLenBadA (zs 1) (zs 0) = 0 ∨ predLenBadA (zs 1) (zs 0) = 1) :=
      paDef_or
        (paDef_eq (paFun_predLenBadA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_predLenBadA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun p₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih p₀ ↦ ?_) φ pIdx
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [predLenBadA_of_fTag_zero hz]; exact Or.inl rfl
  · rw [heq, predLenBadA_eq]; exact Or.inl rfl
  · rw [hmem, predLenBadA_mem]; exact Or.inl rfl
  · rw [hpred, predLenBadA_pred]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp]
    rcases ih _ hlt1 p₀ with h1 | h1 <;> rcases ih _ hlt2 p₀ with h2 | h2 <;>
      simp [bOrA, h1, h2, one_ne_zero_pam]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all]
    exact ih _ hlt2 p₀

@[simp] theorem predLenBadA_neg (pIdx φ : PAM M) :
    predLenBadA pIdx (fNegA φ) = predLenBadA pIdx φ := by
  simp only [fNegA, predLenBadA_imp, predLenBadA_bot]
  rcases predLenBadA_bit pIdx φ with h | h <;> simp [bOrA, h, one_ne_zero_pam]

@[simp] theorem predLenBadA_and (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fAndA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fAndA, predLenBadA_neg, predLenBadA_imp]

@[simp] theorem predLenBadA_or (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fOrA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fOrA, predLenBadA_neg, predLenBadA_imp]

@[simp] theorem predLenBadA_iff (pIdx φ ψ : PAM M) :
    predLenBadA pIdx (fIffA φ ψ) = bOrA (predLenBadA pIdx φ) (predLenBadA pIdx ψ) := by
  simp only [fIffA, predLenBadA_and, predLenBadA_imp]
  rcases predLenBadA_bit pIdx φ with h1 | h1 <;> rcases predLenBadA_bit pIdx ψ with h2 | h2 <;>
    simp [bOrA, h1, h2, one_ne_zero_pam]

@[simp] theorem predLenBadA_ex (pIdx x φ : PAM M) :
    predLenBadA pIdx (fExA x φ) = predLenBadA pIdx φ := by
  simp only [fExA, predLenBadA_neg, predLenBadA_all]

private theorem hasBoundA_of_hygiene {w d h tmpl B : PAM M}
    (hw : w < B) (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ z : PAM M, z < B → z ≠ d → z ≠ h → usesVarA z tmpl = 0) :
    hasBoundA w tmpl = 0 := by
  by_cases hwd : w = d
  · rwa [hwd]
  · by_cases hwh : w = h
    · rwa [hwh]
    · exact hasBoundA_eq_zero_of_usesVarA (hTmpl w hw hwd hwh)

theorem hasFreeA_instPredA_eq_zero {v pIdx d h tmpl B φ : PAM M}
    (hdh : d ≠ h) (hvB : v < B)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < B → w ≠ d → w ≠ h → usesVarA w tmpl = 0)
    (hBad : predLenBadA pIdx φ = 0)
    (hPhi : ∀ w : PAM M, B ≤ w → usesVarA w φ = 0)
    (hfr : hasFreeA v φ = 0) :
    hasFreeA v (instPredA pIdx d h tmpl φ) = 0 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ p₀ d₀ h₀ t₀ B₀ : PAM M,
      d₀ ≠ h₀ → v₀ < B₀ → hasBoundA d₀ t₀ = 0 → hasBoundA h₀ t₀ = 0 →
      (∀ w : PAM M, w < B₀ → w ≠ d₀ → w ≠ h₀ → usesVarA w t₀ = 0) →
      predLenBadA p₀ φ₀ = 0 →
      (∀ w : PAM M, B₀ ≤ w → usesVarA w φ₀ = 0) →
      hasFreeA v₀ φ₀ = 0 →
      hasFreeA v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) = 0) := by
    have hTmplDef : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        ∀ w : PAM M, w < zs 6 → w ≠ zs 3 → w ≠ zs 4 → usesVarA w (zs 5) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 6)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 3))))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 4))))
            (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 5)))
              (paFun_const 0))))))
      simp only [Fin.snoc_last]; rfl
    have hPhiDef : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        ∀ w : PAM M, zs 6 ≤ w → usesVarA w (zs 0) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_le (paFun_weaken (paFun_proj 6)) (paFun_proj (Fin.last 7)))
          (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 7)) (paFun_weaken (paFun_proj 0)))
            (paFun_const 0))))
      simp only [Fin.snoc_last]; rfl
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 3 ≠ zs 4 → zs 1 < zs 6 →
        hasBoundA (zs 3) (zs 5) = 0 → hasBoundA (zs 4) (zs 5) = 0 →
        (∀ w : PAM M, w < zs 6 → w ≠ zs 3 → w ≠ zs 4 → usesVarA w (zs 5) = 0) →
        predLenBadA (zs 2) (zs 0) = 0 →
        (∀ w : PAM M, zs 6 ≤ w → usesVarA w (zs 0) = 0) →
        hasFreeA (zs 1) (zs 0) = 0 →
        hasFreeA (zs 1) (instPredA (zs 2) (zs 3) (zs 4) (zs 5) (zs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 4)))
        (paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 6))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 5)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 5)) (paFun_const 0))
        (paDef_imp hTmplDef
        (paDef_imp (paDef_eq (paFun_predLenBadA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp hPhiDef
        (paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_hasFreeA (paFun_proj 1)
              (paFun_instPredA (paFun_proj 2) (paFun_proj 3) (paFun_proj 4) (paFun_proj 5)
                (paFun_proj 0)))
            (paFun_const 0)))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦ forall_congr' fun d₀ ↦
      forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi₀ hfr₀ ↦
    ?_)
    φ v pIdx d h tmpl B hdh hvB hbd hbh hTmpl hBad hPhi hfr
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, hasFreeA_bot]
  · rw [heq, instPredA_eq]; rwa [heq] at hfr₀
  · rw [hmem, instPredA_mem]; rwa [hmem] at hfr₀
  · rw [hpred, instPredA_pred]
    by_cases hp : fArg1A c = p₀
    · rw [ite_eq_left hp]
      rw [hpred, predLenBadA_pred, ite_eq_left hp] at hBad₀
      have hnot : ¬ (fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0) := by
        intro hbad
        rw [ite_eq_left hbad] at hBad₀
        exact one_ne_zero_pam hBad₀
      have hxs : fArg2A c ≠ 0 := fun hz ↦ hnot (Or.inl hz)
      have htl : fListTailA (fArg2A c) ≠ 0 := fun hz ↦ hnot (Or.inr hz)
      rw [hpred, hasFreeA_pred] at hfr₀
      obtain ⟨hne0, hne1⟩ := fListGetA_ne_of_fListHasA_zero hxs htl hfr₀
      have hlt0 : fListGetA (fArg2A c) 0 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).1 rfl
      have hlt1 : fListGetA (fArg2A c) 1 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).2 rfl
      have hb0 := hasBoundA_of_hygiene hlt0 hbd₀ hbh₀ hTmpl₀
      have hb1 := hasBoundA_of_hygiene hlt1 hbd₀ hbh₀ hTmpl₀
      have hft : hasFreeA v₀ t₀ = 0 ∨ v₀ = d₀ ∨ v₀ = h₀ := by
        by_cases hvd : v₀ = d₀
        · exact Or.inr (Or.inl hvd)
        · by_cases hvh : v₀ = h₀
          · exact Or.inr (Or.inr hvh)
          · exact Or.inl (hasFreeA_eq_zero_of_usesVarA (hTmpl₀ v₀ hv₀ hvd hvh))
      exact hasFreeA_subst2A_ne hne0 hne1 hft hb0 hb1
    · rw [ite_eq_right hp]; rwa [hpred] at hfr₀
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp, bOrA_zero_iff] at hBad₀
    rw [himp, hasFreeA_imp, bOrA_zero_iff] at hfr₀
    have hPhi1 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg1A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.1
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.2
    rw [himp, instPredA_imp, hasFreeA_imp, bOrA_zero_iff]
    exact ⟨ih _ hlt1 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.1 hPhi1 hfr₀.1,
           ih _ hlt2 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.2 hPhi2 hfr₀.2⟩
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all] at hBad₀
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw
      rw [hall, usesVarA_all, bOrA_zero_iff] at hu
      exact hu.2
    rw [hall, instPredA_all, hasFreeA_all, bAndA_zero_iff]
    rw [hall, hasFreeA_all, bAndA_zero_iff] at hfr₀
    rcases hfr₀ with hne | hf2
    · exact Or.inl hne
    · exact Or.inr (ih _ hlt2 v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi2 hf2)

theorem substA_instPredA {u v pIdx d h tmpl B φ : PAM M}
    (hdh : d ≠ h) (huB : u < B) (hvB : v < B)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (hTmpl : ∀ w : PAM M, w < B → w ≠ d → w ≠ h → usesVarA w tmpl = 0)
    (hBad : predLenBadA pIdx φ = 0)
    (hPhi : ∀ w : PAM M, B ≤ w → usesVarA w φ = 0) :
    substA u v (instPredA pIdx d h tmpl φ) =
      instPredA pIdx d h tmpl (substA u v φ) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ u₀ v₀ p₀ d₀ h₀ t₀ B₀ : PAM M,
      d₀ ≠ h₀ → u₀ < B₀ → v₀ < B₀ → hasBoundA d₀ t₀ = 0 → hasBoundA h₀ t₀ = 0 →
      (∀ w : PAM M, w < B₀ → w ≠ d₀ → w ≠ h₀ → usesVarA w t₀ = 0) →
      predLenBadA p₀ φ₀ = 0 →
      (∀ w : PAM M, B₀ ≤ w → usesVarA w φ₀ = 0) →
      substA u₀ v₀ (instPredA p₀ d₀ h₀ t₀ φ₀) =
        instPredA p₀ d₀ h₀ t₀ (substA u₀ v₀ φ₀)) := by
    have hTmplDef : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        ∀ w : PAM M, w < zs 7 → w ≠ zs 4 → w ≠ zs 5 → usesVarA w (zs 6) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_lt (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 7)))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 4))))
          (paDef_imp (paDef_not (paDef_eq (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 5))))
            (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 6)))
              (paFun_const 0))))))
      simp only [Fin.snoc_last]; rfl
    have hPhiDef : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        ∀ w : PAM M, zs 7 ≤ w → usesVarA w (zs 0) = 0) := by
      refine paDefN_congr (fun zs ↦ ?_)
        (paDef_all (paDef_imp (paDef_le (paFun_weaken (paFun_proj 7)) (paFun_proj (Fin.last 8)))
          (paDef_eq (paFun_usesVarA (paFun_proj (Fin.last 8)) (paFun_weaken (paFun_proj 0)))
            (paFun_const 0))))
      simp only [Fin.snoc_last]; rfl
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 4 ≠ zs 5 → zs 1 < zs 7 → zs 2 < zs 7 →
        hasBoundA (zs 4) (zs 6) = 0 → hasBoundA (zs 5) (zs 6) = 0 →
        (∀ w : PAM M, w < zs 7 → w ≠ zs 4 → w ≠ zs 5 → usesVarA w (zs 6) = 0) →
        predLenBadA (zs 3) (zs 0) = 0 →
        (∀ w : PAM M, zs 7 ≤ w → usesVarA w (zs 0) = 0) →
        substA (zs 1) (zs 2) (instPredA (zs 3) (zs 4) (zs 5) (zs 6) (zs 0)) =
          instPredA (zs 3) (zs 4) (zs 5) (zs 6) (substA (zs 1) (zs 2) (zs 0))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
        (paDef_imp (paDef_lt (paFun_proj 1) (paFun_proj 7))
        (paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 7))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 6)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 5) (paFun_proj 6)) (paFun_const 0))
        (paDef_imp hTmplDef
        (paDef_imp (paDef_eq (paFun_predLenBadA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp hPhiDef
          (paDef_eq
            (paFun_substA (paFun_proj 1) (paFun_proj 2)
              (paFun_instPredA (paFun_proj 3) (paFun_proj 4) (paFun_proj 5) (paFun_proj 6)
                (paFun_proj 0)))
            (paFun_instPredA (paFun_proj 3) (paFun_proj 4) (paFun_proj 5) (paFun_proj 6)
              (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦ forall_congr' fun p₀ ↦
      forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun t₀ ↦
      forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi₀ ↦
    ?_)
    φ u v pIdx d h tmpl B hdh huB hvB hbd hbh hTmpl hBad hPhi
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [instPredA_of_fTag_zero hz, substA_bot, substA_of_fTag_zero hz, instPredA_of_fTag_zero hz]
  · rw [heq, instPredA_eq, substA_eq, instPredA_eq]
  · rw [hmem, instPredA_mem, substA_mem, instPredA_mem]
  · rw [hpred, instPredA_pred, substA_pred]
    by_cases hp : fArg1A c = p₀
    · rw [ite_eq_left hp, instPredA_pred, ite_eq_left hp]
      rw [hpred, predLenBadA_pred, ite_eq_left hp] at hBad₀
      have hnot : ¬ (fArg2A c = 0 ∨ fListTailA (fArg2A c) = 0) := by
        intro hbad
        rw [ite_eq_left hbad] at hBad₀
        exact one_ne_zero_pam hBad₀
      have hxs : fArg2A c ≠ 0 := fun hz ↦ hnot (Or.inl hz)
      have htl : fListTailA (fArg2A c) ≠ 0 := fun hz ↦ hnot (Or.inr hz)
      obtain ⟨hlt0, hlt1⟩ := fListLenA_lt_two_of_ne hxs htl
      rw [fListGetA_fListSubstA hlt0, fListGetA_fListSubstA hlt1]
      have hl0 : fListGetA (fArg2A c) 0 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).1 rfl
      have hl1 : fListGetA (fArg2A c) 1 < B₀ := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hu := hPhi₀ _ hge
        rw [hpred, usesVarA_pred] at hu
        simp only [fArg2A_pred] at hu
        exact (fListGetA_ne_of_fListHasA_zero hxs htl hu).2 rfl
      have hudh : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ t₀ = 0 := by
        by_cases hud : u₀ = d₀
        · exact Or.inl hud
        · by_cases huh : u₀ = h₀
          · exact Or.inr (Or.inl huh)
          · exact Or.inr (Or.inr (hTmpl₀ u₀ hu₀ hud huh))
      exact substA_subst2A hd₀ hudh hbd₀ hbh₀
        (hasBoundA_of_hygiene hl0 hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hl1 hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hu₀ hbd₀ hbh₀ hTmpl₀)
        (hasBoundA_of_hygiene hv₀ hbd₀ hbh₀ hTmpl₀)
    · rw [ite_eq_right hp, substA_pred, instPredA_pred, ite_eq_right hp]
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, predLenBadA_imp, bOrA_zero_iff] at hBad₀
    have hPhi1 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg1A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.1
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact hu.2
    rw [himp, instPredA_imp, substA_imp, substA_imp, instPredA_imp,
      ih _ hlt1 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.1 hPhi1,
      ih _ hlt2 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀.2 hPhi2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, predLenBadA_all] at hBad₀
    have hPhi2 : ∀ w : PAM M, B₀ ≤ w → usesVarA w (fArg2A c) = 0 := fun w hw ↦ by
      have hu := hPhi₀ w hw; rw [hall, usesVarA_all, bOrA_zero_iff] at hu; exact hu.2
    rw [hall, instPredA_all, substA_all, substA_all]
    split_ifs with heq
    · rw [instPredA_all]
    · rw [instPredA_all, ih _ hlt2 u₀ v₀ p₀ d₀ h₀ t₀ B₀ hd₀ hu₀ hv₀ hbd₀ hbh₀ hTmpl₀ hBad₀ hPhi2]

theorem ndProvA_instPred_eqPred {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (Γ pIdx d h tmpl x y p xs idx : PAM M)
    (hdh : d ≠ h) (hidx : idx < fListLenA xs) (hget : fListGetA xs idx = x)
    (hbd : hasBoundA d tmpl = 0) (hbh : hasBoundA h tmpl = 0)
    (_hbx : hasBoundA x tmpl = 0) (hby : hasBoundA y tmpl = 0)
    (hb0 : hasBoundA (fListGetA xs 0) tmpl = 0)
    (hb1 : hasBoundA (fListGetA xs 1) tmpl = 0) :
    NDProvA Ax Γ (fImpA (fEqA x y)
      (fImpA (instPredA pIdx d h tmpl (fPredA p xs))
             (instPredA pIdx d h tmpl (fPredA p (fListSetA xs idx y))))) := by
  by_cases hp : p = pIdx
  · subst hp
    rw [instPredA_pred, instPredA_pred, ite_eq_left rfl, ite_eq_left rfl]
    by_cases h0 : idx = 0
    · subst h0
      have hxs : xs ≠ 0 := by
        intro hz; subst hz; rw [fListLenA_zero] at hidx; exact not_lt_zero_pam 0 hidx
      obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_zero_of_ne (y := y) hxs
      rw [hg0, hg1]
      rw [hget] at hb0 ⊢
      refine ndProvA_impI ?_
      have heq0 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA x y) :=
        ndProvA_hyp (ctxMemA_head _ Γ)
      have heq1 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA (fListGetA xs 1) (fListGetA xs 1)) :=
        ndProvA_eqRefl Ax _ (fListGetA xs 1)
      have hl := ndProvA_subst2A_leibniz hAx (fConsA (fEqA x y) Γ) d h
        x (fListGetA xs 1) y (fListGetA xs 1) tmpl hdh hbd hbh hb0 hb1 hby hb1
      exact ndProvA_impE (ndProvA_impE hl heq0) heq1
    · by_cases h1 : idx = 1
      · subst h1
        obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_one_of_ne (y := y) hidx
        rw [hg0, hg1]
        rw [hget] at hb1 ⊢
        refine ndProvA_impI ?_
        have heq0 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA (fListGetA xs 0) (fListGetA xs 0)) :=
          ndProvA_eqRefl Ax _ (fListGetA xs 0)
        have heq1 : NDProvA Ax (fConsA (fEqA x y) Γ) (fEqA x y) :=
          ndProvA_hyp (ctxMemA_head _ Γ)
        have hl := ndProvA_subst2A_leibniz hAx (fConsA (fEqA x y) Γ) d h
          (fListGetA xs 0) x (fListGetA xs 0) y tmpl hdh hbd hbh hb0 hb1 hb0 hby
        exact ndProvA_impE (ndProvA_impE hl heq0) heq1
      · obtain ⟨hg0, hg1⟩ := fListGetA_fListSetA_ge_two (y := y) h0 h1
        rw [hg0, hg1]
        exact ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_head _ _)))
  · rw [instPredA_pred, instPredA_pred, ite_eq_right hp, ite_eq_right hp]
    exact ndProvA_eqPred Ax Γ x y p xs idx hidx hget

end InstPredA

end OpenTuring.ClassicalProof.Arithmetic.Internal
