/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
public import OpenTuring.Arithmetic.Model.PA.Sequences

/-! Arithmetic specifications for certificate codes and proof-enumerator witnesses. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ## 1. Closure Properties of `CProofA A` Inside Any `A ⊨ PA` -/

section CProofAClosure

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_four_pos : ltA A (zeroA A) (ofNatA A 4) :=
  (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 4)

theorem pa_left_le_cM (x y : A) : leA A x (cMA A x y) :=
  pa_le_trans hPA (pa_left_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

theorem pa_right_le_cM (x y : A) : leA A y (cMA A x y) :=
  pa_le_trans hPA (pa_right_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

theorem pa_left_le_cE (x y : A) : leA A x (cEA A x y) :=
  pa_le_trans hPA (pa_left_le_pairC hPA x y)
    (pa_le_trans hPA (pa_le_mul_self_left hPA (ofNatA A 4) _ (pa_four_pos hPA))
      (pa_le_add_self_right _ _))

/-- Single-step `CProofA` constructor when `φ` satisfies `IsCProofStepA` at index `0`. -/
private theorem cProofA_single {φ : A}
    (hstep : ∀ a b : A, betaA A a b (zeroA A) = φ → IsCProofStepA A a b (zeroA A)) :
    CProofA A φ := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) φ with ⟨a, b, _, h0⟩
  refine ⟨cPairA A (zeroA A) (cPairA A a b), ?_, ?_⟩
  · intro i hi
    have hi0 : i = zeroA A :=
      pa_le_antisymm hPA (by simpa [cFstA, pa_cUnpair_cPair hPA] using hi) (pa_zero_le hPA i)
    subst hi0
    simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hstep a b h0
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using h0

theorem cProofA_zero : CProofA A (zeroA A) :=
  cProofA_single hPA fun _ _ h0 => Or.inl h0

theorem cProofA_axA16 (a d h : A) : CProofA A (cAxA16A A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; left
    refine ⟨a, d, h, ?_, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA _ a) (pa_right_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cQ hPA h d)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_right_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA h d)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_right_le_cI hPA _ _)))

theorem cProofA_axA2 (d h : A) : CProofA A (cAxA2A A d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; left
    refine ⟨d, h, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cE hPA d h)
        (pa_le_trans hPA (pa_right_le_cQ hPA h _) (pa_left_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA h _) (pa_left_le_cI hPA _ _)

theorem cProofA_axA5' (a d h : A) : CProofA A (cAxA5'A A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; left
    refine ⟨a, d, h, ?_, ?_, ?_, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA a h)
        (pa_le_trans hPA (pa_right_le_cQ hPA d _) (pa_left_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA d _) (pa_left_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cQ hPA a h)
        (pa_le_trans hPA (pa_right_le_cQ hPA d _) (pa_left_le_cI hPA _ _))

theorem cProofA_axA7 {a d h u : A} (hu : leA A u d) : CProofA A (cAxA7A A a d h u) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; right; left
    refine ⟨a, d, h, u, ?_, ?_, ?_, hu, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA h a) (pa_le_trans hPA (pa_right_le_cI hPA _ _)
        (pa_right_le_cI hPA _ _))
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cI hPA _ d) (pa_left_le_cI hPA _ _)
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cI hPA h a) (pa_le_trans hPA (pa_right_le_cI hPA _ _)
        (pa_right_le_cI hPA _ _))

theorem cProofA_axG {a d h : A} (had : a ≠ d) (hah : a ≠ h) : CProofA A (cAxGA A a d h) :=
  cProofA_single hPA fun _ _ h0 => by
    right; right; right; right; right; left
    refine ⟨a, d, h, ?_, ?_, ?_, had, hah, h0⟩
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cQ hPA a _)
        (pa_le_trans hPA (pa_right_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_left_le_cM hPA d h)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))
    · rw [h0]
      exact pa_le_trans hPA (pa_right_le_cM hPA d h)
        (pa_le_trans hPA (pa_left_le_cI hPA _ _)
          (pa_le_trans hPA (pa_left_le_cI hPA _ _) (pa_left_le_cI hPA _ _)))

private theorem isCProofStepA_congr_prefix {a₁ b₁ a₂ b₂ i : A}
    (hag : ∀ j : A, leA A j i → betaA A a₁ b₁ j = betaA A a₂ b₂ j)
    (h : IsCProofStepA A a₁ b₁ i) : IsCProofStepA A a₂ b₂ i := by
  have hi : betaA A a₁ b₁ i = betaA A a₂ b₂ i := hag i (pa_le_refl hPA i)
  unfold IsCProofStepA at h ⊢
  dsimp only at h ⊢
  rw [← hi]
  rcases h with h0 | h126 | h34 | h5 | h7 | hG | ⟨j1, j2, hj1, hj2, hmp⟩ | ⟨j, d0, hj, hd0, hgen⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h126)
  · exact Or.inr (Or.inr (Or.inl h34))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG)))))
  · right; right; right; right; right; right; left
    refine ⟨j1, j2, hj1, hj2, ?_⟩
    rw [← hag j1 ((pa_lt_iff_le_and_ne hPA).mp hj1).1,
      ← hag j2 ((pa_lt_iff_le_and_ne hPA).mp hj2).1]
    exact hmp
  · right; right; right; right; right; right; right
    refine ⟨j, d0, hj, hd0, ?_⟩
    rw [← hag j ((pa_lt_iff_le_and_ne hPA).mp hj).1]
    exact hgen

/-- Transport `IsCProofStepA` across an index shift `j ↦ offset + j`. -/
private theorem isCProofStepA_shift {a₁ b₁ a₂ b₂ offset i : A}
    (hag : ∀ j : A, leA A j i → betaA A a₂ b₂ (addA A offset j) = betaA A a₁ b₁ j)
    (h : IsCProofStepA A a₁ b₁ i) : IsCProofStepA A a₂ b₂ (addA A offset i) := by
  have hi : betaA A a₂ b₂ (addA A offset i) = betaA A a₁ b₁ i := hag i (pa_le_refl hPA i)
  unfold IsCProofStepA at h ⊢
  dsimp only at h ⊢
  rw [hi]
  rcases h with h0 | h126 | h34 | h5 | h7 | hG | ⟨j1, j2, hj1, hj2, hmp⟩ | ⟨j, d0, hj, hd0, hgen⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h126)
  · exact Or.inr (Or.inr (Or.inl h34))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG)))))
  · right; right; right; right; right; right; left
    refine ⟨addA A offset j1, addA A offset j2, ?_, ?_, ?_⟩
    · rw [pa_add_comm hPA offset j1, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj1
    · rw [pa_add_comm hPA offset j2, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj2
    · rw [hag j1 ((pa_lt_iff_le_and_ne hPA).mp hj1).1, hag j2 ((pa_lt_iff_le_and_ne hPA).mp hj2).1]
      exact hmp
  · right; right; right; right; right; right; right
    refine ⟨addA A offset j, d0, ?_, hd0, ?_⟩
    · rw [pa_add_comm hPA offset j, pa_add_comm hPA offset i]; exact pa_lt_add_right hPA offset hj
    · rw [hag j ((pa_lt_iff_le_and_ne hPA).mp hj).1]
      exact hgen

theorem cProofA_gen (d : A) {φ : A} (hφ : CProofA A φ) : CProofA A (cQA A d φ) := by
  rcases hφ with ⟨n, hsteps, hend⟩
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  rcases pa_beta_extend hPA a b (succA A len) (cQA A d φ) with ⟨a', b', hagree, hs⟩
  refine ⟨cPairA A (succA A len) (cPairA A a' b'), ?_, ?_⟩
  · intro i hi
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hi ⊢
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hile | rfl
    · exact isCProofStepA_congr_prefix hPA
        (fun j hj => (hagree j ((pa_lt_succ_iff_le hPA).mpr (pa_le_trans hPA hj hile))).symm)
        (hsteps i hile)
    · right; right; right; right; right; right; right
      have hlt : ltA A len (succA A len) := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA len)
      refine ⟨len, d, hlt, ?_, ?_⟩
      · rw [hs]; exact pa_left_le_cQ hPA d φ
      · rw [hs, hagree len hlt, hend]
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hs

theorem cProofA_mp {φ ψ : A} (himp : CProofA A (cIA A φ ψ)) (hφ : CProofA A φ) :
    CProofA A ψ := by
  rcases himp with ⟨n₁, hst1, hend1⟩
  rcases hφ with ⟨n₂, hst2, hend2⟩
  let k₁ := cFstA A n₁
  let a₁ := cFstA A (cSndA A n₁)
  let b₁ := cSndA A (cSndA A n₁)
  let k₂ := cFstA A n₂
  let a₂ := cFstA A (cSndA A n₂)
  let b₂ := cSndA A (cSndA A n₂)
  obtain ⟨a₀, b₀, ha1, ha2⟩ := pa_beta_splice hPA k₁ a₁ b₁ k₂ a₂ b₂ (succA A k₁)
    ((pa_le_succ_iff_le_or_eq hPA).mpr (Or.inl (pa_le_refl hPA k₁))) (by
      intro same
      have before := (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA k₁)
      rw [← same] at before
      exact (pa_lt_irrefl hPA k₁ before).elim)
  let kEnd := succA A (addA A (succA A k₁) k₂)
  rcases pa_beta_extend hPA a₀ b₀ kEnd ψ with ⟨a, b, hag, hψ⟩
  refine ⟨cPairA A kEnd (cPairA A a b), ?_, ?_⟩
  · intro i hi
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hi ⊢
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hile | rfl
    · have hag_le : ∀ t : A, leA A t (addA A (succA A k₁) k₂) → betaA A a b t = betaA A a₀ b₀ t :=
        fun t ht => hag t ((pa_lt_succ_iff_le hPA).mpr ht)
      rcases pa_le_total hPA i k₁ with hik1 | hk1i
      · exact isCProofStepA_congr_prefix hPA
          (fun j hj => by
            have hjk1 := pa_le_trans hPA hj hik1
            have hj_end : leA A j (addA A (succA A k₁) k₂) :=
              pa_le_trans hPA hjk1 (pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ,
                pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩ (pa_le_add_self_right _ _))
            rw [hag_le j hj_end, ha1 j hjk1])
          (hst1 i hik1)
      · by_cases hik1' : i = k₁
        · subst hik1'
          exact isCProofStepA_congr_prefix hPA
            (fun j hj => by
              have hj_end' : leA A j (addA A (succA A k₁) k₂) :=
                pa_le_trans hPA hj (pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ,
                  pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩ (pa_le_add_self_right _ _))
              rw [hag_le j hj_end', ha1 j hj])
            (hst1 k₁ (pa_le_refl hPA k₁))
        · have hk1_lt : ltA A k₁ i := (pa_lt_iff_le_and_ne hPA).mpr ⟨hk1i, fun h => hik1' h.symm⟩
          rcases hk1_lt with ⟨j, hj⟩
          have hi_eq : i = addA A (succA A k₁) j := by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hj]
          have hj_le : leA A j k₂ := by
            rw [hi_eq] at hile
            rcases hile with ⟨d, hd⟩
            rw [pa_add_assoc hPA] at hd
            exact ⟨d, pa_add_left_cancel hPA hd⟩
          rw [hi_eq]
          exact isCProofStepA_shift hPA (offset := succA A k₁)
            (fun t ht => by
              have ht2 := pa_le_trans hPA ht hj_le
              have ht_end : leA A (addA A (succA A k₁) t) (addA A (succA A k₁) k₂) := by
                rcases ht2 with ⟨d, hd⟩; exact ⟨d, by rw [pa_add_assoc hPA, hd]⟩
              rw [hag_le _ ht_end, ha2 t ht2])
            (hst2 j hj_le)
    · right; right; right; right; right; right; left
      have hk1_le : leA A k₁ (addA A (succA A k₁) k₂) :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]⟩
          (pa_le_add_self_right _ _)
      have hj1_lt : ltA A k₁ kEnd := (pa_lt_succ_iff_le hPA).mpr hk1_le
      have hj2_lt : ltA A (addA A (succA A k₁) k₂) kEnd :=
        (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)
      refine ⟨k₁, addA A (succA A k₁) k₂, hj1_lt, hj2_lt, ?_⟩
      rw [hag k₁ hj1_lt, ha1 k₁ (pa_le_refl hPA k₁), hend1,
        hag _ hj2_lt, ha2 k₂ (pa_le_refl hPA k₂), hend2, hψ]
  · simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hψ

end CProofAClosure

end OpenTuring.Arithmetic.Model
