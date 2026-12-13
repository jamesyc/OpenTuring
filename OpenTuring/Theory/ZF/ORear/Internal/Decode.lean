/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ProofTransform
public import OpenTuring.Theory.ZF.ORear.Internal.Refutation
public import OpenTuring.Theory.ZF.ORear.Internal.Axioms

/-! Decode the internal numerical syntax with the specified Cantor coordinate order. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section DecodeZFA

variable {M : Type} [PAStructure M] [PAModel M]

theorem zero_ne_one_pam : (0 : PAM M) ≠ 1 :=
  one_ne_zero_pam.symm

theorem natCast_ne_zero_of_ne' {n : ℕ} (h : n ≠ 0) : ((n : ℕ) : PAM M) ≠ 0 :=
  fun heq ↦ h (natCast_inj_pam.mp (by simpa using heq))

theorem lt_mPair_left_of_snd_ne_zero {x y : PAM M} (hy : y ≠ 0) : x < mPair x y := by
  rcases eq_zero_or_exists_succ y with rfl | ⟨y', rfl⟩
  · exact absurd rfl hy
  · by_contra hnot
    rcases le_of_not_gt hnot with ⟨r, hr⟩
    have hle : 2 * mPair x (y' + 1) ≤ 2 * x := by
      refine ⟨2 * r, ?_⟩
      conv_rhs => rw [← hr]
      ring
    have hlb : 2 * x + 1 ≤ 2 * mPair x (y' + 1) := by
      refine ⟨(x + y') * (x + y') + 3 * x + 3 * y' + 1, ?_⟩
      rw [two_mul_mPair]
      ring
    exact lt_irrefl (2 * x) (lt_of_lt_of_le (lt_succ_self_pam (2 * x)) (le_trans hlb hle))

theorem mUnpair_fst_le (n : PAM M) : (mUnpair n).1 ≤ n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact le_mPair_left _ _

theorem mUnpair_snd_le (n : PAM M) : (mUnpair n).2 ≤ n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact le_mPair_right _ _

theorem mUnpair_fst_lt_of_snd_ne_zero {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair n).1 < n := by
  conv_rhs => rw [← mPair_mUnpair n]
  exact lt_mPair_left_of_snd_ne_zero h

private theorem mTag_absurd {t : PAM M} (a b : ℕ)
    (ha : t = ((a : ℕ) : PAM M)) (hb : t = ((b : ℕ) : PAM M))
    (hab : a ≠ b := by decide) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

theorem mTag_le_five_absurd {t : PAM M} (a : ℕ)
    (ha : t = ((a : ℕ) : PAM M)) (h5 : (5 : PAM M) ≤ t)
    (hlt : a < 5 := by decide) : False := by
  have hlt' : t < (5 : PAM M) := by
    rw [ha]
    exact natCast_lt_iff.mpr hlt
  exact not_lt_of_ge h5 hlt'

theorem mTag_cases_five (t : PAM M) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ (5 : PAM M) ≤ t := by
  rcases lt_or_ge t (5 : PAM M) with hlt | hge
  · have h6 : t < (6 : PAM M) := lt_trans hlt (natCast_lt_iff.mpr (by decide : 5 < 6))
    rcases tag_cases_six h6 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact False.elim (not_lt_of_ge (by simpa using h.ge) hlt)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hge))))

def decodeZFStep (L : PAM M → PAM M → PAM M → Prop) (n _arg res : PAM M) : Prop :=
  ((mUnpair n).2 = 0 ∧ res = fEqA (mUnpair (mUnpair n).1).1 (mUnpair (mUnpair n).1).2) ∨
  ((mUnpair n).2 = 1 ∧ res = fMemA (mUnpair (mUnpair n).1).1 (mUnpair (mUnpair n).1).2) ∨
  ((mUnpair n).2 = 2 ∧ ∃ r₁ r₂ : PAM M,
    L (mUnpair (mUnpair n).1).1 0 r₁ ∧ L (mUnpair (mUnpair n).1).2 0 r₂ ∧ res = fImpA r₁ r₂) ∨
  ((mUnpair n).2 = 3 ∧ ∃ r₁ : PAM M,
    L (mUnpair n).1 0 r₁ ∧ res = fNegA r₁) ∨
  ((mUnpair n).2 = 4 ∧ ∃ r₂ : PAM M,
    L (mUnpair (mUnpair n).1).2 0 r₂ ∧ res = fAllA (mUnpair (mUnpair n).1).1 r₂) ∨
  ((5 : PAM M) ≤ (mUnpair n).2 ∧ res = fImpA (fBotA M) (fBotA M))

theorem decodeZF_lt_fst_fst {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair (mUnpair n).1).1 < n :=
  lt_of_le_of_lt (mUnpair_fst_le _) (mUnpair_fst_lt_of_snd_ne_zero h)

theorem decodeZF_lt_fst_snd {n : PAM M} (h : (mUnpair n).2 ≠ 0) :
    (mUnpair (mUnpair n).1).2 < n :=
  lt_of_le_of_lt (mUnpair_snd_le _) (mUnpair_fst_lt_of_snd_ne_zero h)

theorem decodeZFStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {n arg res : PAM M}
    (hm : ∀ c' a' r', c' < n → L₁ c' a' r' → L₂ c' a' r')
    (h : decodeZFStep L₁ n arg res) : decodeZFStep L₂ n arg res := by
  rcases h with h0 | h1 | ⟨h2, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h3, r₁, hr₁, rfl⟩ |
      ⟨h4, r₂, hr₂, rfl⟩ | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h2]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
    exact Or.inr (Or.inr (Or.inl ⟨h2, r₁, r₂,
      hm _ _ _ (decodeZF_lt_fst_fst hne) hr₁, hm _ _ _ (decodeZF_lt_fst_snd hne) hr₂, rfl⟩))
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h3]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, r₁, hm _ _ _ (mUnpair_fst_lt_of_snd_ne_zero hne) hr₁,
      rfl⟩)))
  · have hne : (mUnpair n).2 ≠ 0 := by
      rw [h4]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₂,
      hm _ _ _ (decodeZF_lt_fst_snd hne) hr₂, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

theorem decodeZFStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {n arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < n → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : decodeZFStep L₁ n arg r₁) (h2 : decodeZFStep L₂ n arg r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, a1, b1, ha1, hb1, rfl⟩ |
      ⟨ht1, a1, ha1, rfl⟩ | ⟨ht1, b1, hb1, rfl⟩ | ⟨ht1, rfl⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · rfl
    · exact False.elim (mTag_absurd 0 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 0 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨_, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 1 0 (by simpa using ht1) (by simpa using ht2))
    · rfl
    · exact False.elim (mTag_absurd 1 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 1 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 1 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, b2, ha2, hb2, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 2 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 2 1 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
      rw [hd _ _ _ _ (decodeZF_lt_fst_fst hne) ha1 ha2,
        hd _ _ _ _ (decodeZF_lt_fst_snd hne) hb1 hb2]
    · exact False.elim (mTag_absurd 2 3 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 2 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, a2, ha2, rfl⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 3 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 3 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 3 2 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
      rw [hd _ _ _ _ (mUnpair_fst_lt_of_snd_ne_zero hne) ha1 ha2]
    · exact False.elim (mTag_absurd 3 4 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, b2, hb2, rfl⟩ | ⟨ht2, _⟩
    · exact False.elim (mTag_absurd 4 0 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 1 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 2 (by simpa using ht1) (by simpa using ht2))
    · exact False.elim (mTag_absurd 4 3 (by simpa using ht1) (by simpa using ht2))
    · have hne : (mUnpair n).2 ≠ 0 := by rw [ht1]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
      rw [hd _ _ _ _ (decodeZF_lt_fst_snd hne) hb1 hb2]
    · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht1) ht2)
  · rcases h2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨ht2, _⟩ | ⟨_, rfl⟩
    · exact False.elim (mTag_le_five_absurd 0 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 1 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 2 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 3 (by simpa using ht2) ht1)
    · exact False.elim (mTag_le_five_absurd 4 (by simpa using ht2) ht1)
    · rfl

noncomputable def decodeZFSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := decodeZFStep
  mono := decodeZFStep_mono
  det := decodeZFStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfn := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have hfst := paFun_mUnpair_fst hfn
    have hsnd := paFun_mUnpair_snd hfn
    have hff := paFun_mUnpair_fst hfst
    have hfs := paFun_mUnpair_snd hfst
    have hd0 := paDef_and (paDef_eq hsnd (paFun_const 0)) (paDef_eq hfr (paFun_fEqA hff hfs))
    have hd1 := paDef_and (paDef_eq hsnd (paFun_const 1)) (paDef_eq hfr (paFun_fMemA hff hfs))
    have hd2 := paDef_and (paDef_eq hsnd (paFun_const 2))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfn)) (paFun_weaken (paFun_weaken hff))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfn)) (paFun_weaken (paFun_weaken hfs))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_fImpA (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd3 := paDef_and (paDef_eq hsnd (paFun_const 3))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn) (paFun_weaken hfst)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_fNegA (paFun_proj (Fin.last 3))))))
    have hd4 := paDef_and (paDef_eq hsnd (paFun_const 4))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn) (paFun_weaken hfs)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_fAllA (paFun_weaken hff) (paFun_proj (Fin.last 3))))))
    have hd5 := paDef_and (paDef_le (paFun_const 5) hsnd)
      (paDef_eq hfr (paFun_const (fImpA (fBotA M) (fBotA M))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases mTag_cases_five (mUnpair c).2 with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 2 ≠ 0)
      have hlt1 := decodeZF_lt_fst_fst hne
      have hlt2 := decodeZF_lt_fst_snd hne
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih _ hlt1 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih _ hlt2 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend2 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 ht2 hl2 c arg (fImpA r1 r2) hlt1 hlt2
        (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 3 ≠ 0)
      have hlt := mUnpair_fst_lt_of_snd_ne_zero hne
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih _ hlt 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 c arg (fNegA r1) hlt
        (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, l1, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hne : (mUnpair c).2 ≠ 0 := by rw [ht]; exact natCast_ne_zero_of_ne' (by decide : 4 ≠ 0)
      have hlt := decodeZF_lt_fst_snd hne
      obtain ⟨n1, a1, d1, r2, ht1, hl1⟩ := ih _ hlt 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := decodeZFStep)
        decodeZFStep_mono ht1 hl1 c arg (fAllA (mUnpair (mUnpair c).1).1 r2) hlt
        (fun _ l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r2, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := decodeZFStep)
        decodeZFStep_mono c arg _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

/-- Internal decoder from O'Rear's `mPair`-tagged ZF codes into mod-6 `FOFormula` codes. -/
noncomputable def decodeZFA (n : PAM M) : PAM M :=
  (decodeZFSpec M).eval n 0

theorem paFun_decodeZFA {k : ℕ} {fn : (Fin k → PAM M) → PAM M} (hn : PAFunN k fn) :
    PAFunN k (fun xs ↦ decodeZFA (fn xs)) :=
  (decodeZFSpec M).paFun_app hn (paFun_const 0)

@[simp] theorem decodeZFA_mZfEq (x y : PAM M) :
    decodeZFA (mZfEq x y) = fEqA x y := by
  have h := (decodeZFSpec M).spec (mZfEq x y) 0
  unfold decodeZFA
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · simpa [mZfEq] using hr
  · exact False.elim (mTag_absurd 1 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 2 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 3 0 (by simpa using ht) (by simp [mZfEq]))
  · exact False.elim (mTag_absurd 4 0 (by simpa using ht) (by simp [mZfEq]))
  · simp only [mZfEq, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 0 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfMem (x y : PAM M) :
    decodeZFA (mZfMem x y) = fMemA x y := by
  have h := (decodeZFSpec M).spec (mZfMem x y) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 1 (by simpa using ht) (by simp [mZfMem]))
  · simpa [mZfMem] using hr
  · exact False.elim (mTag_absurd 2 1 (by simpa using ht) (by simp [mZfMem]))
  · exact False.elim (mTag_absurd 3 1 (by simpa using ht) (by simp [mZfMem]))
  · exact False.elim (mTag_absurd 4 1 (by simpa using ht) (by simp [mZfMem]))
  · simp only [mZfMem, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 1 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfImp (φ ψ : PAM M) :
    decodeZFA (mZfImp φ ψ) = fImpA (decodeZFA φ) (decodeZFA ψ) := by
  have h := (decodeZFSpec M).spec (mZfImp φ ψ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, r₂, ⟨_, hr₁⟩, ⟨_, hr₂⟩, hr⟩ |
      ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 2 (by simpa using ht) (by simp [mZfImp]))
  · exact False.elim (mTag_absurd 1 2 (by simpa using ht) (by simp [mZfImp]))
  · simp only [mZfImp, mUnpair_mPair] at hr₁ hr₂ hr; unfold mZfImp; rw [hr, hr₁, hr₂]
  · exact False.elim (mTag_absurd 3 2 (by simpa using ht) (by simp [mZfImp]))
  · exact False.elim (mTag_absurd 4 2 (by simpa using ht) (by simp [mZfImp]))
  · simp only [mZfImp, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 2 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfNot (φ : PAM M) :
    decodeZFA (mZfNot φ) = fNegA (decodeZFA φ) := by
  have h := (decodeZFSpec M).spec (mZfNot φ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₁, ⟨_, hr₁⟩, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 3 (by simpa using ht) (by simp [mZfNot]))
  · exact False.elim (mTag_absurd 1 3 (by simpa using ht) (by simp [mZfNot]))
  · exact False.elim (mTag_absurd 2 3 (by simpa using ht) (by simp [mZfNot]))
  · simp only [mZfNot, mUnpair_mPair] at hr₁ hr; unfold mZfNot; rw [hr, hr₁]
  · exact False.elim (mTag_absurd 4 3 (by simpa using ht) (by simp [mZfNot]))
  · simp only [mZfNot, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 3 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfAll (x φ : PAM M) :
    decodeZFA (mZfAll x φ) = fAllA x (decodeZFA φ) := by
  have h := (decodeZFSpec M).spec (mZfAll x φ) 0
  unfold decodeZFA
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, r₂, ⟨_, hr₂⟩, hr⟩ | ⟨ht, _⟩
  · exact False.elim (mTag_absurd 0 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 1 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 2 4 (by simpa using ht) (by simp [mZfAll]))
  · exact False.elim (mTag_absurd 3 4 (by simpa using ht) (by simp [mZfAll]))
  · simp only [mZfAll, mUnpair_mPair] at hr₂ hr; unfold mZfAll; rw [hr, hr₂]
  · simp only [mZfAll, mUnpair_mPair] at ht
    exact False.elim (mTag_le_five_absurd 4 rfl (by simpa using ht))

@[simp] theorem decodeZFA_mZfEx (x φ : PAM M) :
    decodeZFA (mZfEx x φ) = fExA x (decodeZFA φ) := by
  simp [mZfEx, fExA]

@[simp] theorem decodeZFA_mZfAnd (φ ψ : PAM M) :
    decodeZFA (mZfAnd φ ψ) = fAndA (decodeZFA φ) (decodeZFA ψ) := by
  simp [mZfAnd, fAndA]

@[simp] theorem decodeZFA_mAxExt :
    decodeZFA (mAxExt : PAM M) = foAxExtA M := by
  simp [mAxExt, foAxExtA, fAndA]

@[simp] theorem decodeZFA_mAxRep (φ : PAM M) :
    decodeZFA (mAxRep φ) = foAxRepA (decodeZFA φ) := by
  simp [mAxRep, mAxRepRhs, foAxRepA, foAxRepRhsA, fAndA]

@[simp] theorem decodeZFA_mAxPow :
    decodeZFA (mAxPow : PAM M) = foAxPowA M := by
  simp [mAxPow, foAxPowA]

@[simp] theorem decodeZFA_mAxUni :
    decodeZFA (mAxUni : PAM M) = foAxUniA M := by
  simp [mAxUni, foAxUniA]

@[simp] theorem decodeZFA_mAxInf :
    decodeZFA (mAxInf : PAM M) = foAxInfA M := by
  simp [mAxInf, mAxInfSingleton, foAxInfA, foAxInfSingletonA, fAndA]

end DecodeZFA

end OpenTuring.Theory.ZF.ORear.Internal
