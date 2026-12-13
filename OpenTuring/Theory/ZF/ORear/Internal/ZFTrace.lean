/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Numerals
public import OpenTuring.Theory.ZF.ORear.Internal.Refutation
public import OpenTuring.Theory.ZF.ORear.Internal.Axioms

/-! Internal Hilbert traces and deduction combinators for O'Rear's ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

/-! ## 1. Internal `MZFProvable` and Hilbert Combinators -/

section MZFDeriv

variable {M : Type} [PAStructure M] [PAModel M]

/-- Valid `β`-coded O'Rear ZF trace `(c, d)` of length `n + 1`. -/
def IsZFTraceM (n c d : PAM M) : Prop :=
  ∀ i : PAM M, i ≤ n → MIsZFStep c d i (mBeta c d i)

/-- Provability in O'Rear's Hilbert calculus inside `PAM M`. -/
def MZFProvable (w : PAM M) : Prop :=
  ∃ n c d : PAM M, IsZFTraceM n c d ∧ mBeta c d n = w

theorem mzfInconsistent_iff_mzfProvable :
    MZFInconsistent M ↔ MZFProvable (M := M) (mZfMem 0 0) :=
  Iff.rfl

theorem paDef_isZFTraceM {k : ℕ} {fn fc fd : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (hc : PAFunN k fc) (hd : PAFunN k fd) :
    PADefN k (fun xs ↦ IsZFTraceM (fn xs) (fc xs) (fd xs)) := by
  let fe := fun ys : Fin (k + 1) → PAM M ↦
    mBeta (fc (Fin.init ys)) (fd (Fin.init ys)) (ys (Fin.last k))
  have hfe : PAFunN (k + 1) fe :=
    paFun_mBeta (paFun_weaken hc) (paFun_weaken hd) (paFun_proj (Fin.last k))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_imp
    (paDef_le (paFun_proj (Fin.last k)) (paFun_weaken hn))
    (paDef_mIsZFStep (paFun_weaken hc) (paFun_weaken hd) (paFun_proj (Fin.last k)) hfe)))
  dsimp only [fe]
  simp only [Fin.snoc_last, Fin.init_snoc]
  try exact Iff.rfl

theorem paDef_mzfProvable {k : ℕ} {fw : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw) :
    PADefN k (fun xs ↦ MZFProvable (fw xs)) := by
  have hbody : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      IsZFTraceM (zs (Fin.last k).castSucc.castSucc)
        (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
        (zs (Fin.last k).castSucc.castSucc) =
        fw (Fin.init (Fin.init (Fin.init zs)))) :=
    paDef_and
      (paDef_isZFTraceM
        (paFun_proj (Fin.last k).castSucc.castSucc)
        (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2))))
      (paDef_eq
        (paFun_mBeta (paFun_proj (Fin.last (k + 1)).castSucc) (paFun_proj (Fin.last (k + 2)))
          (paFun_proj (Fin.last k).castSucc.castSucc))
        (paFun_weaken (paFun_weaken (paFun_weaken hw))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbody)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  try exact Iff.rfl

private theorem isZFStep_mono {c₁ d₁ c₂ d₂ i : PAM M}
    (heq : ∀ j ≤ i, mBeta c₂ d₂ j = mBeta c₁ d₁ j)
    (hs : MIsZFStep c₁ d₁ i (mBeta c₁ d₁ i)) :
    MIsZFStep c₂ d₂ i (mBeta c₂ d₂ i) := by
  rw [heq i le_rfl]
  rcases hs with hax | ⟨φ, χ, j₁, j₂, hj1, hj2, hb1, hb2, himp⟩ | ⟨x, φ, j, hj, hb, hall⟩
  · exact Or.inl hax
  · refine Or.inr (Or.inl ⟨φ, χ, j₁, j₂, hj1, hj2, ?_, ?_, himp⟩)
    · rw [heq j₁ (le_of_lt hj1), hb1]
    · rw [heq j₂ (le_of_lt hj2), hb2]
  · refine Or.inr (Or.inr ⟨x, φ, j, hj, ?_, hall⟩)
    rw [heq j (le_of_lt hj), hb]

theorem mzf_ax {w : PAM M} (h : MIsZFAxiom w) : MZFProvable w := by
  obtain ⟨c, d, _, h0⟩ := mBeta_snoc (0 : PAM M) 0 0 w
  refine ⟨0, c, d, fun i hi ↦ ?_, h0⟩
  have hi0 : i = 0 := le_zero_iff_pam.mp hi
  subst hi0
  rw [h0]
  exact Or.inl h

theorem mzf_gen (x : PAM M) {w : PAM M} (h : MZFProvable w) : MZFProvable (mZfAll x w) := by
  obtain ⟨n, c₁, d₁, ht, hl⟩ := h
  obtain ⟨c, d, hprev, hlast⟩ := mBeta_snoc (n + 1) c₁ d₁ (mZfAll x w)
  refine ⟨n + 1, c, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp hi with hilt | rfl
  · refine isZFStep_mono (fun j hj ↦ hprev j (lt_of_le_of_lt hj hilt)) (ht i ?_)
    exact lt_add_one_iff_le.mp hilt
  · rw [hlast]
    refine Or.inr (Or.inr ⟨x, w, n, lt_succ_self_pam n, ?_, rfl⟩)
    rw [hprev n (lt_succ_self_pam n), hl]

theorem mzf_mp {A B : PAM M} (h1 : MZFProvable (mZfImp A B)) (h2 : MZFProvable A) :
    MZFProvable B := by
  obtain ⟨n₁, c₁, d₁, ht₁, hl₁⟩ := h1
  obtain ⟨n₂, c₂, d₂, ht₂, hl₂⟩ := h2
  let N := (n₁ + 1) + (n₂ + 1)
  obtain ⟨ac, dc, hL, hR⟩ := mBeta_concat (n₁ + 1) c₁ d₁ (n₂ + 1) c₂ d₂
  obtain ⟨c, d, hprev, hlast⟩ := mBeta_snoc N ac dc B
  refine ⟨N, c, d, fun i hi ↦ ?_, hlast⟩
  rcases le_iff_lt_or_eq.mp hi with hilt | rfl
  · by_cases hi1 : i < n₁ + 1
    · refine isZFStep_mono (fun j hj ↦ ?_) (ht₁ i (lt_add_one_iff_le.mp hi1))
      have hjN : j < N := lt_of_le_of_lt hj (lt_of_lt_of_le hi1 (le_add_right_pam _ _))
      exact (hprev j hjN).trans (hL j (lt_of_le_of_lt hj hi1))
    · have hge : n₁ + 1 ≤ i := le_of_not_gt hi1
      rcases hge with ⟨k, hk⟩
      have hk_lt : k < n₂ + 1 := by
        have hlt : (n₁ + 1) + k < (n₁ + 1) + (n₂ + 1) := by rw [hk]; exact hilt
        rcases hlt with ⟨r, hr⟩
        exact ⟨r, (add_left_inj_pam (n₁ + 1)).mp (by rw [← hr]; ring)⟩
      have hk_le : k ≤ n₂ := lt_add_one_iff_le.mp hk_lt
      have hi_eq : mBeta c d i = mBeta c₂ d₂ k := by rw [hprev i hilt, ← hk, hR k hk_lt]
      rw [hi_eq]
      rcases ht₂ k hk_le with hax | ⟨φ, χ, j₁, j₂, hj1, hj2, hb1, hb2, himp⟩ | ⟨x, φ, j, hj, hb,
        hall⟩
      · exact Or.inl hax
      · have hj1_lt₂ : j₁ < n₂ + 1 := lt_trans hj1 hk_lt
        have hj2_lt₂ : j₂ < n₂ + 1 := lt_trans hj2 hk_lt
        rcases hk_lt with ⟨s, hs⟩
        have hj1_N : (n₁ + 1) + j₁ < N := by
          rcases hj1 with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj2_N : (n₁ + 1) + j₂ < N := by
          rcases hj2 with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj1_i : (n₁ + 1) + j₁ < i := by
          rcases hj1 with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        have hj2_i : (n₁ + 1) + j₂ < i := by
          rcases hj2 with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        refine Or.inr (Or.inl ⟨φ, χ, (n₁ + 1) + j₁, (n₁ + 1) + j₂, hj1_i, hj2_i, ?_, ?_, himp⟩)
        · rw [hprev _ hj1_N, hR j₁ hj1_lt₂, hb1]
        · rw [hprev _ hj2_N, hR j₂ hj2_lt₂, hb2]
      · have hj_lt₂ : j < n₂ + 1 := lt_trans hj hk_lt
        rcases hk_lt with ⟨s, hs⟩
        have hj_N : (n₁ + 1) + j < N := by
          rcases hj with ⟨r, hr⟩
          exact ⟨r + 1 + s, by dsimp only [N]; rw [← hs, ← hr]; ring⟩
        have hj_i : (n₁ + 1) + j < i := by
          rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hk, ← hr]; ring⟩
        refine Or.inr (Or.inr ⟨x, φ, (n₁ + 1) + j, hj_i, ?_, hall⟩)
        rw [hprev _ hj_N, hR j hj_lt₂, hb]
  · rw [hlast]
    have hn1N : n₁ < N := lt_of_lt_of_le (lt_succ_self_pam n₁) (le_add_right_pam _ _)
    have hn2N : (n₁ + 1) + n₂ < N := ⟨0, by dsimp only [N]; ring⟩
    refine Or.inr (Or.inl ⟨A, mZfImp A B, (n₁ + 1) + n₂, n₁, hn2N, hn1N, ?_, ?_, rfl⟩)
    · rw [hprev _ hn2N, hR n₂ (lt_succ_self_pam n₂), hl₂]
    · rw [hprev n₁ hn1N, hL n₁ (lt_succ_self_pam n₁), hl₁]

/-! ### Propositional Combinators (`B1, B2, B3, 0=0` → `K, S, DNE, EFQ`) -/

theorem mzf_b1 (A B C : PAM M) : MZFProvable (mAxB1 A B C) :=
  mzf_ax (Or.inr (Or.inl ⟨A, B, C, rfl⟩))

theorem mzf_b2 (A : PAM M) : MZFProvable (mAxB2 A) :=
  mzf_ax (Or.inr (Or.inr (Or.inl ⟨A, rfl⟩)))

theorem mzf_b3 (A B : PAM M) : MZFProvable (mAxB3 A B) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, rfl⟩))))

theorem mzf_b4 (x A B : PAM M) : MZFProvable (mAxB4 x A B) :=
  mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, A, B, rfl⟩)))))

theorem mzf_eq00 : MZFProvable (mZfEq (0 : PAM M) 0) :=
  mzf_ax (Or.inl rfl)

theorem mzf_tr {A B C : PAM M} (h1 : MZFProvable (mZfImp A B)) (h2 : MZFProvable (mZfImp B C)) :
    MZFProvable (mZfImp A C) :=
  mzf_mp (mzf_mp (mzf_b1 A B C) h1) h2

theorem mzf_id (A : PAM M) : MZFProvable (mZfImp A A) :=
  mzf_tr (mzf_b3 A A) (mzf_b2 A)

private theorem mzf_l1 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp B C) (mZfImp (mZfNot A) C))) :=
  mzf_tr (mzf_b3 A B) (mzf_b1 (mZfNot A) B C)

private theorem mzf_l2 (A B : PAM M) :
    MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfImp (mZfNot A) A) B)) :=
  mzf_mp (mzf_b1 (mZfImp (mZfNot A) A) A B) (mzf_b2 A)

private theorem mzf_t36 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfNot A) B) C) (mZfImp A C)) :=
  mzf_mp (mzf_b1 A (mZfImp (mZfNot A) B) C) (mzf_b3 A B)

private theorem mzf_t455 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp B (mZfImp (mZfNot A) C))) :=
  mzf_tr (mzf_l1 A (mZfNot B) C) (mzf_t36 B C (mZfImp (mZfNot A) C))

private theorem mzf_t38 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfImp (mZfNot A) A) B) C) (mZfImp (mZfImp A B) C)) :=
  mzf_mp (mzf_b1 (mZfImp A B) (mZfImp (mZfImp (mZfNot A) A) B) C) (mzf_l2 A B)

private theorem mzf_t891 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp (mZfNot B) B)) (mZfImp (mZfImp B C) (mZfImp A C))) :=
  mzf_tr (mzf_b1 A (mZfImp (mZfNot B) B) C) (mzf_t38 B C (mZfImp A C))

private theorem mzf_t12263 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp A B) (mZfImp C B))) :=
  mzf_tr (mzf_t455 A C A) (mzf_t891 C A B)

private theorem mzf_t494 (A B C D : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfNot A) B) C) (mZfImp (mZfImp C D) (mZfImp A D))) :=
  mzf_tr (mzf_t36 A B C) (mzf_b1 A C D)

private theorem mzf_t18 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfNot (mZfImp C C)) B)) :=
  mzf_mp (mzf_l1 (mZfImp C C) A B) (mzf_id C)

private theorem mzf_t43 (A B : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B B)) (mZfImp B B)) :=
  mzf_tr (mzf_t18 A (mZfImp B B) B) (mzf_b2 (mZfImp B B))

private theorem mzf_t10790 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp A A) B) (mZfImp C B)) :=
  mzf_mp (mzf_t494 C (mZfImp A A) (mZfImp A A) B) (mzf_t43 (mZfNot C) A)

private theorem mzf_t20936 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp B (mZfImp C A))) :=
  mzf_tr (mzf_t12263 A A C) (mzf_t10790 A (mZfImp C A) B)

theorem mzf_k (A B : PAM M) : MZFProvable (mZfImp A (mZfImp B A)) :=
  mzf_tr (mzf_t20936 A (mZfNot (mZfImp B A)) B) (mzf_b2 (mZfImp B A))

private theorem mzf_u128 (A B C D : PAM M) :
    MZFProvable (mZfImp A (mZfImp (mZfImp (mZfImp B C) D) (mZfImp (mZfImp A C) D))) :=
  mzf_tr (mzf_t12263 A C B) (mzf_b1 (mZfImp A C) (mZfImp B C) D)

private theorem mzf_u70 (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp (mZfImp (mZfNot A) A) A) B) (mZfImp C B)) :=
  mzf_mp (mzf_t12263 (mZfImp (mZfImp (mZfNot A) A) A) B C) (mzf_b2 A)

private theorem mzf_u5064 (A B C : PAM M) :
    MZFProvable (mZfImp A (mZfImp C (mZfImp (mZfImp A B) B))) :=
  mzf_tr (mzf_u128 A (mZfNot B) B B) (mzf_u70 B (mZfImp (mZfImp A B) B) C)

theorem mzf_ci (A B : PAM M) : MZFProvable (mZfImp A (mZfImp (mZfImp A B) B)) :=
  mzf_tr (mzf_u5064 A B (mZfNot (mZfImp (mZfImp A B) B))) (mzf_b2 (mZfImp (mZfImp A B) B))

theorem mzf_dne (A : PAM M) : MZFProvable (mZfImp (mZfNot (mZfNot A)) A) :=
  mzf_tr (mzf_ci (mZfNot (mZfNot A)) A)
    (mzf_tr (mzf_t36 (mZfNot A) A A) (mzf_b2 A))

theorem mzf_not_imp (A B : PAM M) : MZFProvable (mZfImp (mZfNot A) (mZfImp A B)) :=
  mzf_tr (mzf_ci (mZfNot A) B) (mzf_t36 A B B)

theorem mzf_swap (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B C)) (mZfImp B (mZfImp A C))) :=
  mzf_tr (mzf_b1 A (mZfImp B C) C)
    (mzf_mp (mzf_b1 B (mZfImp (mZfImp B C) C) (mZfImp A C)) (mzf_ci B C))

theorem mzf_prefix (B C A : PAM M) :
    MZFProvable (mZfImp (mZfImp B C) (mZfImp (mZfImp A B) (mZfImp A C))) :=
  mzf_mp (mzf_swap (mZfImp A B) (mZfImp B C) (mZfImp A C)) (mzf_b1 A B C)

theorem mzf_absurd (A : PAM M) : MZFProvable (mZfImp (mZfImp A (mZfNot A)) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_b1 (mZfNot (mZfNot A)) A (mZfNot A)) (mzf_dne A)) (mzf_b2 (mZfNot A))

theorem mzf_dni (A : PAM M) : MZFProvable (mZfImp A (mZfNot (mZfNot A))) :=
  mzf_tr (mzf_b3 A (mZfNot (mZfNot A))) (mzf_absurd (mZfNot A))

theorem mzf_w (A B : PAM M) : MZFProvable (mZfImp (mZfImp A (mZfImp A B)) (mZfImp A B)) :=
  mzf_tr (mzf_mp (mzf_prefix (mZfImp A B) (mZfImp (mZfNot (mZfImp A B)) B) A)
      (mzf_b3 (mZfImp A B) B))
    (mzf_tr (mzf_swap A (mZfNot (mZfImp A B)) B) (mzf_b2 (mZfImp A B)))

theorem mzf_s (A B C : PAM M) :
    MZFProvable (mZfImp (mZfImp A (mZfImp B C)) (mZfImp (mZfImp A B) (mZfImp A C))) :=
  mzf_tr (mzf_tr (mzf_swap A B C) (mzf_prefix B (mZfImp A C) A))
    (mzf_mp (mzf_prefix (mZfImp A (mZfImp A C)) (mZfImp A C) (mZfImp A B)) (mzf_w A C))

theorem mzf_contrapose {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfNot B) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_swap A (mZfNot B) (mZfNot A)) (mzf_tr h (mzf_b3 B (mZfNot A))))
    (mzf_absurd A)

theorem mzf_andE1 {A B : PAM M} (h : MZFProvable (mZfAnd A B)) : MZFProvable A :=
  mzf_mp (mzf_tr (mzf_contrapose (mzf_not_imp A (mZfNot B))) (mzf_dne A)) h

theorem mzf_andE2 {A B : PAM M} (h : MZFProvable (mZfAnd A B)) : MZFProvable B :=
  mzf_mp (mzf_tr (mzf_contrapose (mzf_k (mZfNot B) A)) (mzf_dne B)) h

theorem mzf_case_split {A B C : PAM M}
    (h1 : MZFProvable (mZfImp (mZfNot A) C)) (h2 : MZFProvable (mZfImp B C)) :
    MZFProvable (mZfImp (mZfImp A B) C) := by
  have hnc_a : MZFProvable (mZfImp (mZfNot C) A) := mzf_tr (mzf_contrapose h1) (mzf_dne A)
  have h_ab_nc_b : MZFProvable (mZfImp (mZfImp A B) (mZfImp (mZfNot C) B)) :=
    mzf_mp (mzf_b1 (mZfNot C) A B) hnc_a
  have h_nc_b_c : MZFProvable (mZfImp (mZfImp (mZfNot C) B) (mZfImp (mZfNot C) C)) :=
    mzf_mp (mzf_prefix B C (mZfNot C)) h2
  exact mzf_tr (mzf_tr h_ab_nc_b h_nc_b_c) (mzf_b2 C)

theorem mzf_gen_imp (x : PAM M) {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfAll x A) (mZfAll x B)) :=
  mzf_mp (mzf_b4 x A B) (mzf_gen x h)

theorem mzf_gen_ex (x : PAM M) {A B : PAM M} (h : MZFProvable (mZfImp A B)) :
    MZFProvable (mZfImp (mZfEx x A) (mZfEx x B)) :=
  mzf_contrapose (mzf_gen_imp x (mzf_contrapose h))

end MZFDeriv

end OpenTuring.Theory.ZF.ORear.Internal
