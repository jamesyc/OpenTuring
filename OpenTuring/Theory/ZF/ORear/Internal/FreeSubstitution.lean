/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.GroupedFormulaStep
public import OpenTuring.Theory.ZF.ORear.Internal.Decode

/-! Criterion for capture-free substitution and predicate absence. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section FreeForA

variable {M : Type} [PAStructure M] [PAModel M]

private theorem tag02_disj' {c : PAM M}
    (ht : fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2)
    (b : ℕ) (hb : fTagA c = ((b : ℕ) : PAM M))
    (hb0 : 0 ≠ b := by decide) (hb1 : 1 ≠ b := by decide)
    (hb2 : 2 ≠ b := by decide) : False := by
  rcases ht with h | h | h
  · exact fTag_absurd' 0 b (by simpa only [Nat.cast_zero] using h) hb hb0
  · exact fTag_absurd' 1 b (by simpa only [Nat.cast_one] using h) hb hb1
  · exact fTag_absurd' 2 b (by simpa only [Nat.cast_ofNat] using h) hb hb2

def noPredStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2) ∧ res = 1) ∨
  (fTagA c = 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁)

noncomputable def noPredAlgebra (M : Type) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ _ := 0
  bottom _ _ := 1
  equality _ _ := 1
  membership _ _ := 1
  predicate _ _ := 0
  imp := bAndA
  quantify _ _ r := r
  childArg_fun _ _ := paFun_const 0
  bottom_fun _ _ := paFun_const 1
  equality_fun _ _ := paFun_const 1
  membership_fun _ _ := paFun_const 1
  predicate_fun _ _ := paFun_const 0
  imp_fun hx hy := paFun_bAndA hx hy
  quantify_fun _ _ hr := hr

noncomputable def noPredSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (noPredAlgebra M).toSpecAs noPredStep (by
    funext L c a r
    apply propext
    simp only [noPredStep, FormulaAlgebra.step, formulaStep, noPredAlgebra,
      or_and_right, or_assoc])

theorem noPredStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : noPredStep L₁ c arg res) : noPredStep L₂ c arg res :=
  (noPredSpec M).mono (arg := arg) hm h

theorem noPredStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : noPredStep L₁ c arg r₁) (h2 : noPredStep L₂ c arg r₂) : r₁ = r₂ :=
  (noPredSpec M).det (arg := arg) hd h1 h2

/-- Predicate-free check (`1` iff `φ` contains no `fPredA` subformulas). -/
noncomputable def noPredA (φ : PAM M) : PAM M :=
  (noPredSpec M).eval φ 0

theorem paFun_noPredA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ noPredA (fφ xs)) :=
  (noPredSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem noPredA_of_fTag_le_two {φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2) : noPredA φ = 1 := by
  have h := (noPredSpec M).spec φ 0
  unfold noPredA
  rcases h with ⟨_, hr⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag02_disj' ht 3 (by simpa only [Nat.cast_ofNat] using h3))
  · exact False.elim (tag02_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag02_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem noPredA_bot : noPredA (fBotA M) = 1 :=
  noPredA_of_fTag_le_two (Or.inl fTagA_zero)

@[simp] theorem noPredA_eq (x y : PAM M) : noPredA (fEqA x y) = 1 :=
  noPredA_of_fTag_le_two (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem noPredA_mem (x y : PAM M) : noPredA (fMemA x y) = 1 :=
  noPredA_of_fTag_le_two (Or.inr (Or.inr (fTagA_mem x y)))

@[simp] theorem noPredA_pred (i xs : PAM M) : noPredA (fPredA i xs) = 0 := by
  simpa only [noPredA, noPredSpec, FormulaAlgebra.toSpecAs_eq, noPredAlgebra]
    using! (noPredAlgebra M).eval_pred 0 i xs

@[simp] theorem noPredA_imp (φ ψ : PAM M) :
    noPredA (fImpA φ ψ) = bAndA (noPredA φ) (noPredA ψ) := by
  simpa only [noPredA, noPredSpec, FormulaAlgebra.toSpecAs_eq, noPredAlgebra]
    using! (noPredAlgebra M).eval_imp 0 φ ψ

@[simp] theorem noPredA_all (x φ : PAM M) : noPredA (fAllA x φ) = noPredA φ := by
  simpa only [noPredA, noPredSpec, FormulaAlgebra.toSpecAs_eq, noPredAlgebra]
    using! (noPredAlgebra M).eval_all 0 x φ

@[simp] theorem noPredA_neg (φ : PAM M) : noPredA (fNegA φ) = if noPredA φ ≠ 0 then 1 else 0 := by
  simp [fNegA, bAndA, one_ne_zero_pam]

theorem noPredA_neg_eq_one {φ : PAM M} (h : noPredA φ = 1) : noPredA (fNegA φ) = 1 := by
  simp [fNegA, h, bAndA, one_ne_zero_pam]

theorem noPredA_and_eq_one {φ ψ : PAM M} (h1 : noPredA φ = 1) (h2 : noPredA ψ = 1) :
    noPredA (fAndA φ ψ) = 1 := by
  simp [fAndA, fNegA, h1, h2, bAndA, one_ne_zero_pam]

theorem noPredA_iff_eq_one {φ ψ : PAM M} (h1 : noPredA φ = 1) (h2 : noPredA ψ = 1) :
    noPredA (fIffA φ ψ) = 1 := by
  simp only [fIffA]
  exact noPredA_and_eq_one (by simp [h1, h2, bAndA, one_ne_zero_pam])
    (by simp [h1, h2, bAndA, one_ne_zero_pam])

theorem noPredA_ex_eq_one {x φ : PAM M} (h : noPredA φ = 1) : noPredA (fExA x φ) = 1 := by
  simp [fExA, fNegA, h, bAndA, one_ne_zero_pam]

theorem noPredA_decodeZFA (w : PAM M) : noPredA (decodeZFA w) = 1 := by
  have hdef : PADef1 (fun w₀ : PAM M ↦ noPredA (decodeZFA w₀) = 1) :=
    paDef_eq (paFun_noPredA (paFun_decodeZFA (paFun_proj 0))) (paFun_const 1)
  refine strong_ind1 hdef (fun c ih ↦ ?_) w
  rcases mTag_cases_five (mUnpair c).2 with ht | ht | ht | ht | ht | ht
  · have hc : decodeZFA c = fEqA (mUnpair (mUnpair c).1).1 (mUnpair (mUnpair c).1).2 := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfEq _ _
    rw [hc, noPredA_eq]
  · have hc : decodeZFA c = fMemA (mUnpair (mUnpair c).1).1 (mUnpair (mUnpair c).1).2 := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfMem _ _
    rw [hc, noPredA_mem]
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
    have hc : decodeZFA c =
        fImpA (decodeZFA (mUnpair (mUnpair c).1).1) (decodeZFA (mUnpair (mUnpair c).1).2) := by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfImp _ _
    rw [hc, noPredA_imp, ih _ (decodeZF_lt_fst_fst hne), ih _ (decodeZF_lt_fst_snd hne),
      bAndA_eq_one_iff]
    exact ⟨one_ne_zero_pam, one_ne_zero_pam⟩
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
    have hc : decodeZFA c = fNegA (decodeZFA (mUnpair c).1) := by
      conv_lhs => rw [← mPair_mUnpair c, ht]
      exact decodeZFA_mZfNot _
    rw [hc]
    exact noPredA_neg_eq_one (ih _ (mUnpair_fst_lt_of_snd_ne_zero hne))
  · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
    have hc : decodeZFA c = fAllA (mUnpair (mUnpair c).1).1 (decodeZFA (mUnpair (mUnpair c).1).2) :=
      by
      conv_lhs => rw [← mPair_mUnpair c, ht, ← mPair_mUnpair (mUnpair c).1]
      exact decodeZFA_mZfAll _ _
    rw [hc, noPredA_all]
    exact ih _ (decodeZF_lt_fst_snd hne)
  · have hs := (decodeZFSpec M).spec c 0
    have hc : decodeZFA c = fImpA (fBotA M) (fBotA M) := by
      unfold decodeZFA
      rcases hs with ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨_, hr⟩
      · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht') ht)
      · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht') ht)
      · exact hr
    rw [hc, noPredA_imp, noPredA_bot]
    simp [bAndA, one_ne_zero_pam]

theorem noPredA_bit (φ : PAM M) : noPredA φ = 0 ∨ noPredA φ = 1 := by
  have hdef : PADef1 (fun z : PAM M ↦ noPredA z = 0 ∨ noPredA z = 1) :=
    paDef_or (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 0))
      (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
  refine strong_ind1 hdef (fun c ih ↦ ?_) φ
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [noPredA_of_fTag_le_two (Or.inl hz)]; exact Or.inr rfl
  · rw [h, noPredA_eq]; exact Or.inr rfl
  · rw [h, noPredA_mem]; exact Or.inr rfl
  · rw [h, noPredA_pred]; exact Or.inl rfl
  · rw [h, noPredA_imp]; unfold bAndA; split_ifs <;> simp
  · have hlt : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all]; exact ih _ hlt

theorem noPredA_substA {x y φ : PAM M} (hp : noPredA φ = 1) : noPredA (substA x y φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (substA x₀ y₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
          (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hpc ↦ ?_) φ x y hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rwa [substA_of_fTag_zero hz]
  · rw [h, substA_eq, noPredA_eq]
  · rw [h, substA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    have h1 : noPredA (fArg1A c) = 1 := (noPredA_bit _).resolve_left hpc.1
    have h2 : noPredA (fArg2A c) = 1 := (noPredA_bit _).resolve_left hpc.2
    rw [h, substA_imp, noPredA_imp, ih _ hlt₁ x₀ y₀ h1, ih _ hlt₂ x₀ y₀ h2, bAndA_eq_one_iff]
    exact ⟨one_ne_zero_pam, one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, substA_all]
    by_cases hzx : fArg1A c = x₀
    · rw [ite_eq_left hzx, noPredA_all]; exact hpc
    · rw [ite_eq_right hzx, noPredA_all]; exact ih _ hlt₂ x₀ y₀ hpc

def freeForStep (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  ((fTagA c = 0 ∨ fTagA c = 1 ∨ fTagA c = 2 ∨ fTagA c = 3) ∧ res = 1) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) arg r₁ ∧ L (fArg2A c) arg r₂ ∧
    res = bAndA r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) arg r₁ ∧
    res = bOrA (bEqA (fArg1A c) (mUnpair arg).1)
      (bAndA (bOrA (bNotA (bEqA (fArg1A c) (mUnpair arg).2))
        (bNotA (hasFreeA (mUnpair arg).1 (fArg2A c)))) r₁))

noncomputable def freeForAlgebra (M : Type) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ a := a
  bottom _ _ := 1
  equality _ _ := 1
  membership _ _ := 1
  predicate _ _ := 1
  imp := bAndA
  quantify c a r :=
    bOrA (bEqA (fArg1A c) (mUnpair a).1)
      (bAndA (bOrA (bNotA (bEqA (fArg1A c) (mUnpair a).2))
        (bNotA (hasFreeA (mUnpair a).1 (fArg2A c)))) r)
  childArg_fun _ ha := ha
  bottom_fun _ _ := paFun_const 1
  equality_fun _ _ := paFun_const 1
  membership_fun _ _ := paFun_const 1
  predicate_fun _ _ := paFun_const 1
  imp_fun hx hy := paFun_bAndA hx hy
  quantify_fun hc ha hr :=
    paFun_bOrA (paFun_bEqA (paFun_fArg1A hc) (paFun_mUnpair_fst ha))
      (paFun_bAndA (paFun_bOrA
        (paFun_bNotA (paFun_bEqA (paFun_fArg1A hc) (paFun_mUnpair_snd ha)))
        (paFun_bNotA (paFun_hasFreeA (paFun_mUnpair_fst ha) (paFun_fArg2A hc)))) hr)

noncomputable def freeForSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (freeForAlgebra M).toSpecAs freeForStep (by
    funext L c a r
    apply propext
    simp only [freeForStep, FormulaAlgebra.step, formulaStep, freeForAlgebra,
      or_and_right, or_assoc])

theorem freeForStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : freeForStep L₁ c arg res) : freeForStep L₂ c arg res :=
  (freeForSpec M).mono hm h

theorem freeForStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : freeForStep L₁ c arg r₁) (h2 : freeForStep L₂ c arg r₂) : r₁ = r₂ :=
  (freeForSpec M).det hd h1 h2

noncomputable def freeForA (x y φ : PAM M) : PAM M :=
  (freeForSpec M).eval φ (mPair x y)

theorem paFun_freeForA {k : ℕ} {fx fy fφ : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freeForA (fx xs) (fy xs) (fφ xs)) :=
  (freeForSpec M).paFun_app hφ (paFun_mPair hx hy)

@[simp] theorem freeForA_of_fTag_le_three {x y φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) : freeForA x y φ = 1 := by
  have h := (freeForSpec M).spec φ (mPair x y)
  unfold freeForA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem freeForA_bot (x y : PAM M) : freeForA x y (fBotA M) = 1 :=
  freeForA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem freeForA_eq (x y a b : PAM M) : freeForA x y (fEqA a b) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq a b)))

@[simp] theorem freeForA_mem (x y a b : PAM M) : freeForA x y (fMemA a b) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem a b))))

@[simp] theorem freeForA_pred (x y i xs : PAM M) : freeForA x y (fPredA i xs) = 1 :=
  freeForA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred i xs))))

@[simp] theorem freeForA_imp (x y φ ψ : PAM M) :
    freeForA x y (fImpA φ ψ) = bAndA (freeForA x y φ) (freeForA x y ψ) := by
  simpa only [freeForA, freeForSpec, FormulaAlgebra.toSpecAs_eq, freeForAlgebra]
    using! (freeForAlgebra M).eval_imp (mPair x y) φ ψ

@[simp] theorem freeForA_all (x y z φ : PAM M) :
    freeForA x y (fAllA z φ) =
      bOrA (bEqA z x)
        (bAndA (bOrA (bNotA (bEqA z y)) (bNotA (hasFreeA x φ))) (freeForA x y φ)) := by
  simpa only [freeForA, freeForSpec, FormulaAlgebra.toSpecAs_eq, freeForAlgebra, fArg1A_all, fArg2A_all, mUnpair_mPair]
    using! (freeForAlgebra M).eval_all (mPair x y) z φ

theorem bOrA_ne_zero_iff_pam (a b : PAM M) : bOrA a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  unfold Ne; rw [bOrA_zero_iff]; tauto

theorem bAndA_ne_zero_iff_pam (a b : PAM M) : bAndA a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  unfold Ne; rw [bAndA_zero_iff]; tauto

theorem bNotA_ne_zero_iff_pam (a : PAM M) : bNotA a ≠ 0 ↔ a = 0 := by
  unfold Ne; rw [bNotA_zero_iff]; tauto

theorem bEqA_ne_zero_iff_pam (a b : PAM M) : bEqA a b ≠ 0 ↔ a = b := by
  unfold Ne; rw [bEqA_zero_iff]; tauto

theorem freeForA_bit (x y φ : PAM M) : freeForA x y φ = 0 ∨ freeForA x y φ = 1 := by
  rcases fCasesA φ with hz | h | h | h | h | h
  · rw [freeForA_of_fTag_le_three (Or.inl hz)]; exact Or.inr rfl
  · rw [h, freeForA_eq]; exact Or.inr rfl
  · rw [h, freeForA_mem]; exact Or.inr rfl
  · rw [h, freeForA_pred]; exact Or.inr rfl
  · rw [h, freeForA_imp]; unfold bAndA; split_ifs <;> simp
  · rw [h, freeForA_all]; unfold bOrA; split_ifs <;> simp

theorem freeForA_of_hasFreeA_zero {x y φ : PAM M} (hf : hasFreeA x φ = 0) :
    freeForA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasFreeA x₀ φ₀ = 0 → freeForA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasFreeA (xs 1) (xs 0) = 0 → freeForA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hfc ↦ ?_) φ x y hf
  rcases fCasesA c with hz | h | h | h | h | h
  · exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, freeForA_eq]
  · rw [h, freeForA_mem]
  · rw [h, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_imp, bOrA_zero_iff] at hfc
    rw [h, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ y₀ hfc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ y₀ hfc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, bEqA_ne_zero_iff_pam] at hfc
    rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
      bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
      bNotA_ne_zero_iff_pam, bEqA_zero_iff]
    by_cases hzx : fArg1A c = x₀
    · exact Or.inl hzx
    · have hf2 : hasFreeA x₀ (fArg2A c) = 0 := hfc.resolve_left (Ne.symm hzx)
      refine Or.inr ⟨Or.inr hf2, ?_⟩
      rw [ih _ hlt₂ x₀ y₀ hf2]
      exact one_ne_zero_pam

theorem freeForA_of_hasBoundA_zero {x y φ : PAM M} (hb : hasBoundA y φ = 0) :
    freeForA x y φ = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    hasBoundA y₀ φ₀ = 0 → freeForA x₀ y₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        hasBoundA (xs 2) (xs 0) = 0 → freeForA (xs 1) (xs 2) (xs 0) = 1) :=
      paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hbc ↦ ?_) φ x y hb
  rcases fCasesA c with hz | h | h | h | h | h
  · exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, freeForA_eq]
  · rw [h, freeForA_mem]
  · rw [h, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_imp, bOrA_zero_iff] at hbc
    rw [h, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ y₀ hbc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ y₀ hbc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbc
    rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
      bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
      bNotA_ne_zero_iff_pam, bEqA_zero_iff]
    refine Or.inr ⟨Or.inl hbc.1.symm, ?_⟩
    rw [ih _ hlt₂ x₀ y₀ hbc.2]
    exact one_ne_zero_pam

theorem freeForA_of_usesVarA_left {x y φ : PAM M} (hu : usesVarA x φ = 0) :
    freeForA x y φ = 1 :=
  freeForA_of_hasFreeA_zero (hasFreeA_eq_zero_of_usesVarA hu)

theorem freeForA_of_usesVarA_right {x y φ : PAM M} (hu : usesVarA y φ = 0) :
    freeForA x y φ = 1 :=
  freeForA_of_hasBoundA_zero (hasBoundA_eq_zero_of_usesVarA hu)

theorem freeForA_substA_back {x z φ : PAM M} (hu : usesVarA z φ = 0) :
    freeForA z x (substA x z φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ z₀ : PAM M,
      usesVarA z₀ φ₀ = 0 → freeForA z₀ x₀ (substA x₀ z₀ φ₀) = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        usesVarA (xs 2) (xs 0) = 0 → freeForA (xs 2) (xs 1) (substA (xs 1) (xs 2) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_eq (paFun_freeForA (paFun_proj 2) (paFun_proj 1)
          (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun z₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ z₀ huc ↦ ?_) φ x z hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]; exact freeForA_of_fTag_le_three (Or.inl hz)
  · rw [h, substA_eq, freeForA_eq]
  · rw [h, substA_mem, freeForA_mem]
  · rw [h, substA_pred, freeForA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_imp, bOrA_zero_iff] at huc
    rw [h, substA_imp, freeForA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [ih _ hlt₁ x₀ z₀ huc.1]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ x₀ z₀ huc.2]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huc
    have hwz : fArg1A c ≠ z₀ := huc.1.symm
    by_cases hwx : fArg1A c = x₀
    · rw [h, substA_all, ite_eq_left hwx]
      rw [freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff]
      refine Or.inr ⟨Or.inr (hasFreeA_eq_zero_of_usesVarA huc.2), ?_⟩
      rw [freeForA_of_usesVarA_left huc.2]
      exact one_ne_zero_pam
    · rw [h, substA_all, ite_eq_right hwx]
      rw [freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff]
      refine Or.inr ⟨Or.inl hwx, ?_⟩
      rw [ih _ hlt₂ x₀ z₀ huc.2]
      exact one_ne_zero_pam

end FreeForA

end OpenTuring.Theory.ZF.ORear.Internal
