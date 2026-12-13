/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Syntax

/-! Internal variable lists and injective renaming. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

section Helpers

variable {M : Type*} [PAStructure M] [PAModel M]

theorem fTag_absurd' {c : PAM M} (a b : ℕ)
    (ha : fTagA c = ((a : ℕ) : PAM M)) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem tag12_disj' {c : PAM M} (ht1 : fTagA c = 1 ∨ fTagA c = 2)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb1 : 1 ≠ b := by decide) (hb2 : 2 ≠ b := by decide) : False := by
  rcases ht1 with h | h
  · exact fTag_absurd' 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd' 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2

theorem tag03_disj' {c : PAM M}
    (ht : fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb0 : 0 ≠ b := by decide) (hb1 : 1 ≠ b := by decide)
    (hb2 : 2 ≠ b := by decide) (hb3 : 3 ≠ b := by decide) : False := by
  rcases ht with h | h | h | h
  · exact fTag_absurd' 0 b (by simpa only [Nat.cast_zero] using h) hb hb0
  · exact fTag_absurd' 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd' 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2
  · exact fTag_absurd' 3 b (by simpa only [Nat.cast_ofNat] using h) hb hb3

end Helpers


section VarTransform

variable {M : Type*} [PAStructure M] [PAModel M]

def listSubstStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) arg rt ∧
    res = fConsA (if fListHeadA c = (mUnpair arg).1 then (mUnpair arg).2 else fListHeadA c) rt)

theorem listSubstStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listSubstStep L₁ c arg res) : listSubstStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listSubstStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listSubstStep L₁ c arg r₁) (h2 : listSubstStep L₂ c arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listSubstSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listSubstStep
  mono := listSubstStep_mono
  det := listSubstStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    have hrep := paFun_ite
      (paDef_eq (paFun_weaken hhead) (paFun_mUnpair_fst (paFun_weaken hfa)))
      (paFun_mUnpair_snd (paFun_weaken hfa))
      (paFun_weaken hhead)
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfa) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_fConsA hrep (paFun_proj (Fin.last 3)))))))
  step_ex c arg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listSubstStep) listSubstStep_mono c arg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) arg
      let head' := if fListHeadA c = (mUnpair arg).1 then (mUnpair arg).2 else fListHeadA c
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listSubstStep) listSubstStep_mono ht1 hl1 c arg
          (fConsA head' rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Substitute variable `x ↦ y` inside an internal variable list code `c`. -/
noncomputable def fListSubstA (x y c : PAM M) : PAM M :=
  (listSubstSpec M).eval c (mPair x y)

theorem paFun_fListSubstA {k : ℕ} {fx fy fc : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListSubstA (fx xs) (fy xs) (fc xs)) :=
  (listSubstSpec M).paFun_app hc (paFun_mPair hx hy)

@[simp] theorem fListSubstA_zero (x y : PAM M) : fListSubstA x y 0 = 0 := by
  have h := (listSubstSpec M).spec 0 (mPair x y)
  unfold fListSubstA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListSubstA_cons (x y v vs : PAM M) :
    fListSubstA x y (fConsA v vs) = fConsA (if v = x then y else v) (fListSubstA x y vs) := by
  have h := (listSubstSpec M).spec (fConsA v vs) (mPair x y)
  unfold fListSubstA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero v vs)
  · rw [fListHeadA_cons, mUnpair_mPair] at hr
    rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem fListSubstA_self (x c : PAM M) : fListSubstA x x c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ : PAM M, fListSubstA x₀ x₀ c₀ = c₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListSubstA (xs 1) (xs 1) (xs 0) = xs 0) :=
      paDef_eq (paFun_fListSubstA (paFun_proj 1) (paFun_proj 1) (paFun_proj 0)) (paFun_proj 0)
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ ↦ ?_) c x
  by_cases hc : c₀ = 0
  · subst hc; exact fListSubstA_zero x₀ x₀
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀]
    split_ifs with h
    · rw [← h, ← hc']
    · exact hc'.symm

theorem fListHasA_fListSubstA_self {x y c : PAM M} (hxy : x ≠ y) :
    fListHasA x (fListSubstA x y c) = 0 := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, x₀ ≠ y₀ →
      fListHasA x₀ (fListSubstA x₀ y₀ c₀) = 0) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 1 ≠ xs 2 → fListHasA (xs 1) (fListSubstA (xs 1) (xs 2) (xs 0)) = 0) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ hne ↦ ?_) c x y hxy
  by_cases hc : c₀ = 0
  · subst hc; rw [fListSubstA_zero, fListHasA_zero]
  · conv_lhs => rw [fConsA_eta hc, fListSubstA_cons, fListHasA_cons]
    have htail := ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ hne
    rw [htail, bOrA_zero_iff, bEqA_zero_iff]
    refine ⟨?_, rfl⟩
    split_ifs with heq
    · exact hne
    · exact Ne.symm heq

theorem fListHasA_fListSubstA_ne {v x y c : PAM M} (hvx : v ≠ x) (hvy : v ≠ y) :
    fListHasA v (fListSubstA x y c) = fListHasA v c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ v₀ x₀ y₀ : PAM M, v₀ ≠ x₀ → v₀ ≠ y₀ →
      fListHasA v₀ (fListSubstA x₀ y₀ c₀) = fListHasA v₀ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        xs 1 ≠ xs 2 → xs 1 ≠ xs 3 →
        fListHasA (xs 1) (fListSubstA (xs 2) (xs 3) (xs 0)) = fListHasA (xs 1) (xs 0)) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 3)))
          (paDef_eq
            (paFun_fListHasA (paFun_proj 1)
              (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
            (paFun_fListHasA (paFun_proj 1) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun v₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih v₀ x₀ y₀ h1 h2 ↦ ?_) c v x y hvx hvy
  by_cases hc : c₀ = 0
  · subst hc; rw [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListHasA_cons]
    conv_rhs => rw [hc', fListHasA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) v₀ x₀ y₀ h1 h2]
    split_ifs with heq
    · rw [(bEqA_zero_iff _ _).mpr h2, (bEqA_zero_iff _ _).mpr (heq ▸ h1)]
    · rfl

theorem fListSubstA_noop {x y c : PAM M} (h : fListHasA x c = 0) :
    fListSubstA x y c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, fListHasA x₀ c₀ = 0 →
      fListSubstA x₀ y₀ c₀ = c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 0 → fListSubstA (xs 1) (xs 2) (xs 0) = xs 0) :=
      paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ hz ↦ ?_) c x y h
  by_cases hc : c₀ = 0
  · subst hc; exact fListSubstA_zero x₀ y₀
  · have hc' := fConsA_eta hc
    rw [hc', fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hz
    conv_lhs => rw [hc', fListSubstA_cons]
    rw [ite_eq_right hz.1.symm, ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ hz.2, ← hc']

theorem fListSubstA_cancel {x y z c : PAM M} (h : fListHasA y c = 0) :
    fListSubstA y z (fListSubstA x y c) = fListSubstA x z c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ x₀ y₀ z₀ : PAM M, fListHasA y₀ c₀ = 0 →
      fListSubstA y₀ z₀ (fListSubstA x₀ y₀ c₀) = fListSubstA x₀ z₀ c₀) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListHasA (xs 2) (xs 0) = 0 →
        fListSubstA (xs 2) (xs 3) (fListSubstA (xs 1) (xs 2) (xs 0)) =
          fListSubstA (xs 1) (xs 3) (xs 0)) :=
      paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq
          (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
            (paFun_fListSubstA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih x₀ y₀ z₀ hz ↦ ?_) c x y z h
  by_cases hc : c₀ = 0
  · subst hc; simp [fListSubstA_zero]
  · have hc' := fConsA_eta hc
    rw [hc', fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hz
    conv_lhs => rw [hc', fListSubstA_cons, fListSubstA_cons]
    conv_rhs => rw [hc', fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) x₀ y₀ z₀ hz.2]
    by_cases h1 : fListHeadA c₀ = x₀
    · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right hz.1.symm, ite_eq_right h1]

/-! ### Swap-list and block-swap variable renamings (`rEval`) -/

/-- Single transposition `(x y)` applied to `w`. -/
noncomputable def swap1A (x y w : PAM M) : PAM M :=
  if w = x then y else if w = y then x else w

theorem paFun_swap1A {k : ℕ} {fx fy fw : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hw : PAFunN k fw) :
    PAFunN k (fun xs ↦ swap1A (fx xs) (fy xs) (fw xs)) :=
  paFun_ite (paDef_eq hw hx) hy (paFun_ite (paDef_eq hw hy) hx hw)

theorem swap1A_invol (x y w : PAM M) : swap1A x y (swap1A x y w) = w := by
  unfold swap1A
  split_ifs with h1 h2 h3 h4 <;> simp_all

theorem swap1A_inj (x y : PAM M) : Function.Injective (swap1A x y) :=
  fun _ _ h ↦ by simpa [swap1A_invol] using congrArg (swap1A x y) h

def swapListStep (L : PAM M → PAM M → PAM M → Prop) (l v res : PAM M) : Prop :=
  (l = 0 ∧ res = v) ∨
  (l ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA l) v rt ∧
    res = swap1A (mUnpair (fListHeadA l)).1 (mUnpair (fListHeadA l)).2 rt)

theorem swapListStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {l v res : PAM M}
    (hm : ∀ c' v' r', c' < l → L₁ c' v' r' → L₂ c' v' r')
    (h : swapListStep L₁ l v res) : swapListStep L₂ l v res := by
  rcases h with h0 | ⟨hl, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hl, rt, hm _ _ _ (fListTailA_lt hl) hrt, hr⟩

theorem swapListStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {l v r₁ r₂ : PAM M}
    (hd : ∀ c' v' s₁ s₂, c' < l → L₁ c' v' s₁ → L₂ c' v' s₂ → s₁ = s₂)
    (h1 : swapListStep L₁ l v r₁) (h2 : swapListStep L₂ l v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hl, rfl⟩ | ⟨hl, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hl2, _⟩
    · rfl
    · exact absurd hl hl2
  · rcases h2 with ⟨hl2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hl2 hl
    · rw [hd _ _ _ _ (fListTailA_lt hl) hrt1 hrt2]

noncomputable def swapListSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := swapListStep
  mono := swapListStep_mono
  det := swapListStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfv := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr hfv))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfv) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_swap1A (paFun_mUnpair_fst (paFun_weaken hhead))
              (paFun_mUnpair_snd (paFun_weaken hhead)) (paFun_proj (Fin.last 3)))))))
  step_ex l v ih := by
    by_cases hl : l = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := swapListStep) swapListStep_mono l v v (Or.inl ⟨hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA l) (fListTailA_lt hl) v
      let p := fListHeadA l
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := swapListStep) swapListStep_mono ht1 hl1 l v
          (swap1A (mUnpair p).1 (mUnpair p).2 rt) (fListTailA_lt hl)
          (fun _ hlk ↦ Or.inr ⟨hl, rt, hlk, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Evaluate a `fConsA`-list of transpositions `mPair x y` on variable `v`. -/
noncomputable def swapListEval (l v : PAM M) : PAM M :=
  (swapListSpec M).eval l v

theorem paFun_swapListEval {k : ℕ} {fl fv : (Fin k → PAM M) → PAM M}
    (hl : PAFunN k fl) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ swapListEval (fl xs) (fv xs)) :=
  (swapListSpec M).paFun_app hl hv

@[simp] theorem swapListEval_zero (v : PAM M) : swapListEval 0 v = v := by
  have h := (swapListSpec M).spec 0 v
  unfold swapListEval
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem swapListEval_cons (p rest v : PAM M) :
    swapListEval (fConsA p rest) v = swap1A (mUnpair p).1 (mUnpair p).2 (swapListEval rest v) := by
  have h := (swapListSpec M).spec (fConsA p rest) v
  unfold swapListEval
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero p rest)
  · rw [fListHeadA_cons] at hr
    rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem swapListEval_inj (l : PAM M) : Function.Injective (swapListEval l) := by
  have hdef : PADef1 (fun l₀ : PAM M ↦ ∀ v₁ v₂ : PAM M,
      swapListEval l₀ v₁ = swapListEval l₀ v₂ → v₁ = v₂) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        swapListEval (xs 0) (xs 1) = swapListEval (xs 0) (xs 2) → xs 1 = xs 2) :=
      paDef_imp
        (paDef_eq (paFun_swapListEval (paFun_proj 0) (paFun_proj 1))
          (paFun_swapListEval (paFun_proj 0) (paFun_proj 2)))
        (paDef_eq (paFun_proj 1) (paFun_proj 2))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₁ ↦ forall_congr' fun v₂ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine fun v₁ v₂ h ↦ strong_ind1 hdef (fun l₀ ih a₁ a₂ ha ↦ ?_) l v₁ v₂ h
  by_cases hl : l₀ = 0
  · subst hl; simpa using ha
  · have hl' := fConsA_eta hl
    rw [hl', swapListEval_cons, swapListEval_cons] at ha
    exact ih (fListTailA l₀) (fListTailA_lt hl) a₁ a₂ (swap1A_inj _ _ ha)

/-- Disjoint block swap between `[a, a + len)` and `[b, b + len)` (defaults to `id` if `¬ (a + len ≤
b)`). -/
noncomputable def blockSwapA (len a b v : PAM M) : PAM M :=
  if a + len ≤ b then
    if a ≤ v ∧ v < a + len then b + (v - a)
    else if b ≤ v ∧ v < b + len then a + (v - b)
    else v
  else v

theorem paFun_blockSwapA {k : ℕ} {flen fa fb fv : (Fin k → PAM M) → PAM M}
    (hlen : PAFunN k flen) (ha : PAFunN k fa) (hb : PAFunN k fb) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ blockSwapA (flen xs) (fa xs) (fb xs) (fv xs)) :=
  paFun_ite (paDef_le (paFun_add ha hlen) hb)
    (paFun_ite (paDef_and (paDef_le ha hv) (paDef_lt hv (paFun_add ha hlen)))
      (paFun_add hb (paFun_sub hv ha))
      (paFun_ite (paDef_and (paDef_le hb hv) (paDef_lt hv (paFun_add hb hlen)))
        (paFun_add ha (paFun_sub hv hb))
        hv))
    hv

theorem blockSwapA_invol (len a b v : PAM M) :
    blockSwapA len a b (blockSwapA len a b v) = v := by
  unfold blockSwapA
  by_cases hdisj : a + len ≤ b
  · simp only [hdisj, ↓reduceIte]
    by_cases h1 : a ≤ v ∧ v < a + len
    · simp only [h1, and_self, ↓reduceIte]
      have hvd : v - a < len := by
        have hlt : a + (v - a) < a + len := by
          rw [← (sub_eq_iff_eq_add_pam h1.1).mp rfl]
          exact h1.2
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam a).mp (by rw [← hr]; ring)⟩
      have hge_b : b ≤ b + (v - a) := le_add_right_pam b _
      have hlt_b : b + (v - a) < b + len := by
        rcases hvd with ⟨r, hr⟩
        exact ⟨r, by rw [← hr]; ring⟩
      have hnot1 : ¬ (a ≤ b + (v - a) ∧ b + (v - a) < a + len) := by
        intro hbad
        exact not_lt_of_ge (le_trans hdisj hge_b) hbad.2
      simp only [hnot1, ↓reduceIte, hge_b, hlt_b, and_self]
      rw [add_comm b (v - a), add_sub_cancel_right_pam, ← (sub_eq_iff_eq_add_pam h1.1).mp rfl]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b ≤ v ∧ v < b + len
      · simp only [h2, and_self, ↓reduceIte]
        have hvd : v - b < len := by
          have hlt : b + (v - b) < b + len := by
            rw [← (sub_eq_iff_eq_add_pam h2.1).mp rfl]
            exact h2.2
          rcases hlt with ⟨r, hr⟩
          exact ⟨r, (add_left_inj_pam b).mp (by rw [← hr]; ring)⟩
        have hge_a : a ≤ a + (v - b) := le_add_right_pam a _
        have hlt_a : a + (v - b) < a + len := by
          rcases hvd with ⟨r, hr⟩
          exact ⟨r, by rw [← hr]; ring⟩
        simp only [hge_a, hlt_a, and_self, ↓reduceIte]
        rw [add_comm a (v - b), add_sub_cancel_right_pam, ← (sub_eq_iff_eq_add_pam h2.1).mp rfl]
      · simp only [h2, ↓reduceIte, h1]
  · simp [hdisj]

theorem blockSwapA_inj (len a b : PAM M) : Function.Injective (blockSwapA len a b) :=
  fun _ _ h ↦ by simpa [blockSwapA_invol] using congrArg (blockSwapA len a b) h

/-- Constructor for swap-list renaming argument (`0` gives identity). -/
noncomputable def rSwapsA (l : PAM M) : PAM M := 2 * l

/-- Constructor for block-swap renaming argument `[a, a + len) ↔ [b, b + len)`. -/
noncomputable def rBlockSwapA (len a b : PAM M) : PAM M := 2 * mPair len (mPair a b) + 1

/-- Evaluate a variable-renaming code `rArg` on variable `v`. Unconditionally injective in `v`. -/
noncomputable def rEval (rArg v : PAM M) : PAM M :=
  if rArg % 2 = 0 then swapListEval (rArg / 2) v
  else
    let p := rArg / 2
    blockSwapA (mUnpair p).1 (mUnpair (mUnpair p).2).1 (mUnpair (mUnpair p).2).2 v

theorem paFun_rEval {k : ℕ} {fr fv : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hv : PAFunN k fv) : PAFunN k (fun xs ↦ rEval (fr xs) (fv xs)) :=
  paFun_ite (paDef_eq (paFun_mod hr (paFun_const 2)) (paFun_const 0))
    (paFun_swapListEval (paFun_div hr (paFun_const 2)) hv)
    (paFun_blockSwapA
      (paFun_mUnpair_fst (paFun_div hr (paFun_const 2)))
      (paFun_mUnpair_fst (paFun_mUnpair_snd (paFun_div hr (paFun_const 2))))
      (paFun_mUnpair_snd (paFun_mUnpair_snd (paFun_div hr (paFun_const 2))))
      hv)

@[simp] theorem rEval_zero (v : PAM M) : rEval 0 v = v := by
  have hd : (0 : PAM M) / 2 = 0 ∧ (0 : PAM M) % 2 = 0 :=
    (div_mod_eq_iff (natCast_lt_iff.mpr (by decide : 0 < 2))).mpr (by ring)
  simp [rEval, hd.1, hd.2]

@[simp] theorem rEval_rSwapsA (l v : PAM M) : rEval (rSwapsA l) v = swapListEval l v := by
  have hd : (2 * l) / 2 = l ∧ (2 * l) % 2 = 0 :=
    (div_mod_eq_iff (natCast_lt_iff.mpr (by decide : 0 < 2))).mpr (by ring)
  simp [rEval, rSwapsA, hd.1, hd.2]

theorem rEval_rBlockSwapA (len a b v : PAM M) :
    rEval (rBlockSwapA len a b) v = blockSwapA len a b v := by
  have hd : (2 * mPair len (mPair a b) + 1) / 2 = mPair len (mPair a b) ∧
      (2 * mPair len (mPair a b) + 1) % 2 = 1 :=
    (div_mod_eq_iff (a := (2 : PAM M) * mPair len (mPair a b) + 1) (b := 2)
      (q := mPair len (mPair a b)) (r := 1)
      (by simpa using (natCast_lt_iff (M := M) (m := 1) (n := 2)).mpr (by decide : 1 < 2))).mpr rfl
  simp [rEval, rBlockSwapA, hd.1, hd.2, one_ne_zero_pam, mUnpair_mPair]

theorem rEval_inj (rArg : PAM M) : Function.Injective (rEval rArg) := by
  unfold rEval
  split_ifs
  · exact swapListEval_inj _
  · exact blockSwapA_inj _ _ _

def listRenameStep (L : PAM M → PAM M → PAM M → Prop) (c rArg res : PAM M) : Prop :=
  (c = 0 ∧ res = 0) ∨
  (c ≠ 0 ∧ ∃ rt : PAM M, L (fListTailA c) rArg rt ∧ res = fConsA (rEval rArg (fListHeadA c)) rt)

theorem listRenameStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : listRenameStep L₁ c rArg res) : listRenameStep L₂ c rArg res := by
  rcases h with h0 | ⟨hc, rt, hrt, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc, rt, hm _ _ _ (fListTailA_lt hc) hrt, hr⟩

theorem listRenameStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c rArg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : listRenameStep L₁ c rArg r₁) (h2 : listRenameStep L₂ c rArg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hc, rfl⟩ | ⟨hc, rt1, hrt1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hc2, _⟩
    · rfl
    · exact absurd hc hc2
  · rcases h2 with ⟨hc2, _⟩ | ⟨_, rt2, hrt2, rfl⟩
    · exact absurd hc2 hc
    · rw [hd _ _ _ _ (fListTailA_lt hc) hrt1 hrt2]

noncomputable def listRenameSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := listRenameStep
  mono := listRenameStep_mono
  det := listRenameStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfrArg := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htail := paFun_fListTailA hfc
    have hhead := paFun_fListHeadA hfc
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0)))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_ex (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
            (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken htail)
            (paFun_weaken hfrArg) (paFun_proj (Fin.last 3)))
          (paDef_eq (paFun_weaken hfr)
            (paFun_fConsA (paFun_rEval (paFun_weaken hfrArg) (paFun_weaken hhead))
              (paFun_proj (Fin.last 3)))))))
  step_ex c rArg ih := by
    by_cases hc : c = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := listRenameStep) listRenameStep_mono c rArg 0 (Or.inl ⟨hc, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, rt, ht1, hl1⟩ := ih (fListTailA c) (fListTailA_lt hc) rArg
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := listRenameStep) listRenameStep_mono ht1 hl1 c rArg
          (fConsA (rEval rArg (fListHeadA c)) rt) (fListTailA_lt hc)
          (fun _ hl ↦ Or.inr ⟨hc, rt, hl, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

/-- Apply variable renaming `rArg` to every variable in list code `c`. -/
noncomputable def fListRenameA (rArg c : PAM M) : PAM M :=
  (listRenameSpec M).eval c rArg

theorem paFun_fListRenameA {k : ℕ} {fr fc : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ fListRenameA (fr xs) (fc xs)) :=
  (listRenameSpec M).paFun_app hc hr

@[simp] theorem fListRenameA_zero (rArg : PAM M) : fListRenameA rArg 0 = 0 := by
  have h := (listRenameSpec M).spec 0 rArg
  unfold fListRenameA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

@[simp] theorem fListRenameA_cons (rArg x xs : PAM M) :
    fListRenameA rArg (fConsA x xs) = fConsA (rEval rArg x) (fListRenameA rArg xs) := by
  have h := (listRenameSpec M).spec (fConsA x xs) rArg
  unfold fListRenameA
  rcases h with ⟨h0, _⟩ | ⟨_, rt, ⟨_, hrt⟩, hr⟩
  · exact absurd h0 (fConsA_ne_zero x xs)
  · rw [fListHeadA_cons] at hr; rw [fListTailA_cons] at hrt
    rw [hr, hrt]

theorem fListRenameA_zero_map (c : PAM M) : fListRenameA 0 c = c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ fListRenameA 0 c₀ = c₀) :=
    paDef_eq (paFun_fListRenameA (paFun_const 0) (paFun_proj 0)) (paFun_proj 0)
  refine strong_ind1 hdef (fun c₀ ih ↦ ?_) c
  by_cases hc : c₀ = 0
  · subst hc; exact fListRenameA_zero 0
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, rEval_zero, ih (fListTailA c₀) (fListTailA_lt hc)]
    exact hc'.symm

theorem fListHasA_fListRenameA (rArg v c : PAM M) :
    fListHasA (rEval rArg v) (fListRenameA rArg c) = fListHasA v c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ v₀ : PAM M,
      fListHasA (rEval r₀ v₀) (fListRenameA r₀ c₀) = fListHasA v₀ c₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (rEval (xs 1) (xs 2)) (fListRenameA (xs 1) (xs 0)) =
          fListHasA (xs 2) (xs 0)) :=
      paDef_eq
        (paFun_fListHasA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)))
        (paFun_fListHasA (paFun_proj 2) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun r₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ v₀ ↦ ?_) c rArg v
  by_cases hc : c₀ = 0
  · subst hc; rw [fListRenameA_zero, fListHasA_zero, fListHasA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListRenameA_cons, fListHasA_cons]
    conv_rhs => rw [hc', fListHasA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) r₀ v₀]
    by_cases hv : v₀ = fListHeadA c₀
    · rw [hv]; simp [bEqA]
    · have hne : rEval r₀ v₀ ≠ rEval r₀ (fListHeadA c₀) := fun heq ↦ hv ((rEval_inj r₀) heq)
      rw [(bEqA_zero_iff _ _).mpr hne, (bEqA_zero_iff _ _).mpr hv]

theorem fListRenameA_fListSubstA (rArg x y c : PAM M) :
    fListRenameA rArg (fListSubstA x y c) =
      fListSubstA (rEval rArg x) (rEval rArg y) (fListRenameA rArg c) := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ r₀ x₀ y₀ : PAM M,
      fListRenameA r₀ (fListSubstA x₀ y₀ c₀) =
        fListSubstA (rEval r₀ x₀) (rEval r₀ y₀) (fListRenameA r₀ c₀)) := by
    have hbody : PADefN 4 (fun xs : Fin 4 → PAM M ↦
        fListRenameA (xs 1) (fListSubstA (xs 2) (xs 3) (xs 0)) =
          fListSubstA (rEval (xs 1) (xs 2)) (rEval (xs 1) (xs 3)) (fListRenameA (xs 1) (xs 0))) :=
      paDef_eq
        (paFun_fListRenameA (paFun_proj 1)
          (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3) (paFun_proj 0)))
        (paFun_fListSubstA (paFun_rEval (paFun_proj 1) (paFun_proj 2))
          (paFun_rEval (paFun_proj 1) (paFun_proj 3))
          (paFun_fListRenameA (paFun_proj 1) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun r₀ ↦ forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c₀ ih r₀ x₀ y₀ ↦ ?_) c rArg x y
  by_cases hc : c₀ = 0
  · subst hc; simp [fListRenameA_zero, fListSubstA_zero]
  · have hc' := fConsA_eta hc
    conv_lhs => rw [hc', fListSubstA_cons, fListRenameA_cons]
    conv_rhs => rw [hc', fListRenameA_cons, fListSubstA_cons]
    rw [ih (fListTailA c₀) (fListTailA_lt hc) r₀ x₀ y₀]
    by_cases hh : fListHeadA c₀ = x₀
    · have hh' : rEval r₀ (fListHeadA c₀) = rEval r₀ x₀ := congrArg _ hh
      rw [ite_eq_left hh, ite_eq_left hh']
    · have hh' : rEval r₀ (fListHeadA c₀) ≠ rEval r₀ x₀ := fun e ↦ hh ((rEval_inj r₀) e)
      rw [ite_eq_right hh, ite_eq_right hh']

end VarTransform

end OpenTuring.ClassicalProof.Arithmetic.Internal
