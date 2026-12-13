/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.AxiomRenaming
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ProofTransform
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
public import OpenTuring.Theory.ZF.ORear.Internal.Axioms

/-! Arithmetic helpers and the internal well-founded-part templates. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

theorem pam_nat_lt {j k : ℕ} (h : j < k) : (j : PAM M) < (k : PAM M) :=
  natCast_lt_iff.mpr h

theorem pam_nat_ne {j k : ℕ} (h : j ≠ k) : (j : PAM M) ≠ (k : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

theorem pam_add_nat_lt_add (a : PAM M) {j k : ℕ} (h : j < k) :
    a + (j : PAM M) < a + (k : PAM M) :=
  add_lt_add_left_pam (pam_nat_lt h) a

private theorem pam_lt_of_lt_of_add {x a : PAM M} (hx : x < a) (k : PAM M) : x < a + k :=
  lt_of_lt_of_le hx (le_add_right_pam a k)

private theorem pam_lt_add_nat {x a : PAM M} (hx : x < a) (k : ℕ) : x < a + (k : PAM M) :=
  pam_lt_of_lt_of_add hx (k : PAM M)

private theorem pam_add_comm_lt {x a : PAM M} (hx : x < a) (k : ℕ) : x ≠ a + (k : PAM M) :=
  ne_of_lt (pam_lt_add_nat hx k)

omit [PAModel M] in
theorem add_one_le_of_lt {a b : PAM M} (h : a < b) : a + 1 ≤ b := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk⟩

theorem sub_one_lt_of_pos {a : PAM M} (h : 0 < a) : a - 1 < a := by
  rcases h with ⟨k, hk⟩
  have h1 : (1 : PAM M) ≤ a := by refine ⟨k, ?_⟩; rw [← hk]; ring
  have heq : a - 1 + 1 = a := by
    have hadd := add_sub_of_le_pam h1
    rwa [add_comm] at hadd
  exact ⟨0, by rw [add_zero, heq]⟩

theorem add_sub_one_pam (n : PAM M) : n + 1 - 1 = n :=
  add_sub_cancel_right_pam n 1

theorem exists_add_one_of_ne_zero {n : PAM M} (hn : n ≠ 0) :
    ∃ m : PAM M, n = m + 1 := by
  have hpos : 0 < n := lt_of_le_of_ne (zero_le_pam n) (Ne.symm hn)
  rcases hpos with ⟨k, hk⟩
  exact ⟨k, by rw [← hk]; ring⟩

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

theorem fListHasA_append_eq_one (v p q : PAM M) :
    fListHasA v (fListAppendA p q) = 1 ↔ fListHasA v p = 1 ∨ fListHasA v q = 1 := by
  have hdef : PADef1 (fun p₀ : PAM M ↦ ∀ v₀ q₀ : PAM M,
      fListHasA v₀ (fListAppendA p₀ q₀) = 1 ↔ fListHasA v₀ p₀ = 1 ∨ fListHasA v₀ q₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (fListAppendA (xs 0) (xs 2)) = 1 ↔
          fListHasA (xs 1) (xs 0) = 1 ∨ fListHasA (xs 1) (xs 2) = 1) :=
      paDef_iff
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_fListAppendA (paFun_proj 0) (paFun_proj 2))) (paFun_const 1))
        (paDef_or
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 2)) (paFun_const 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun q₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun p₀ ih v₀ q₀ ↦ ?_) p v q
  by_cases hp : p₀ = 0
  · subst hp; simp [fListAppendA_zero, one_ne_zero_pam.symm]
  · have hη := fConsA_eta hp
    conv_lhs => rw [hη, fListAppendA_cons, fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff,
      not_not]
    conv_rhs => rw [hη, fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
    have iht := ih (fListTailA p₀) (fListTailA_lt hp) v₀ q₀
    have hbit : ∀ x : PAM M, (x = 1) ↔ (x ≠ 0 ∧ (x = 0 ∨ x = 1)) := fun x ↦ by
      constructor
      · intro h; rw [h]; exact ⟨one_ne_zero_pam, Or.inr rfl⟩
      · rintro ⟨hne, h0 | h1⟩
        · exact absurd h0 hne
        · exact h1
    constructor
    · rintro (heq | htail)
      · exact Or.inl (Or.inl heq)
      · have h1 : fListHasA v₀ (fListAppendA (fListTailA p₀) q₀) = 1 :=
          (hbit _).mpr ⟨htail, fListHasA_bit _ _⟩
        rcases iht.mp h1 with ht1 | hq1
        · exact Or.inl (Or.inr (by rw [ht1]; exact one_ne_zero_pam))
        · exact Or.inr hq1
    · rintro ((heq | hpt) | hq1)
      · exact Or.inl heq
      · have hp1 : fListHasA v₀ (fListTailA p₀) = 1 :=
          (hbit _).mpr ⟨hpt, fListHasA_bit _ _⟩
        have ha1 := iht.mpr (Or.inl hp1)
        exact Or.inr (by rw [ha1]; exact one_ne_zero_pam)
      · have ha1 := iht.mpr (Or.inr hq1)
        exact Or.inr (by rw [ha1]; exact one_ne_zero_pam)

theorem fListHasA_append_left (v p q : PAM M) (h : fListHasA v p = 1) :
    fListHasA v (fListAppendA p q) = 1 :=
  (fListHasA_append_eq_one v p q).mpr (Or.inl h)

theorem fListHasA_head_eq_one (x xs : PAM M) : fListHasA x (fConsA x xs) = 1 := by
  rw [fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
  exact Or.inl rfl

theorem fListHasA_tail_eq_one {x y xs : PAM M} (h : fListHasA x xs = 1) :
    fListHasA x (fConsA y xs) = 1 := by
  rw [fListHasA_cons, bOrA_eq_one_iff]
  exact Or.inr (by rw [h]; exact one_ne_zero_pam)

theorem fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

theorem sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

theorem paFun_pairC {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs ↦ pairC (PAM M) (f xs) (g xs)) :=
  paFunN_congr (fun xs ↦ (pairC_pam_eq (f xs) (g xs)).symm) (paFun_mPair hg hf)

theorem paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

theorem paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

theorem fstC_pairC_pam (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

theorem sndC_pairC_pam (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

theorem fstC_le_pam (z : PAM M) : fstC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_fstC_le pam_models_PA z)

theorem sndC_le_pam (z : PAM M) : sndC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_sndC_le pam_models_PA z)

theorem left_le_pairC_pam (x y : PAM M) : x ≤ pairC (PAM M) x y :=
  (leA_pam_iff _ _).mp (pa_left_le_pairC pam_models_PA x y)

theorem right_le_pairC_pam (x y : PAM M) : y ≤ pairC (PAM M) x y :=
  (leA_pam_iff _ _).mp (pa_right_le_pairC pam_models_PA x y)

theorem pairC_eq_zero_iff_pam (x y : PAM M) : pairC (PAM M) x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_zero_iff_pam.mp (h ▸ left_le_pairC_pam x y),
      le_zero_iff_pam.mp (h ▸ right_le_pairC_pam x y)⟩
  · rintro ⟨rfl, rfl⟩
    rw [pairC_pam_eq, mPair_zero_zero]

private theorem mul_four_le_of_div4 (c : PAM M) : 4 * (c / 4) ≤ c := by
  have hdm := div_add_mod_pam c (4 : PAM M)
  have hle : 4 * (c / 4) ≤ 4 * (c / 4) + c % 4 := le_add_right_pam (4 * (c / 4)) (c % 4)
  rwa [hdm] at hle

private theorem div4_lt_of_pos {c : PAM M} (hc : 0 < c) : c / 4 < c := by
  by_cases hq : c / 4 = 0
  · rw [hq]; exact hc
  · have hq_pos : 0 < c / 4 := lt_of_le_of_ne (zero_le_pam _) (Ne.symm hq)
    have hmul : c / 4 < 4 * (c / 4) := by
      have h1 : (c / 4) * 1 < (c / 4) * 4 := by
        rcases hq_pos with ⟨r, hr⟩
        have h3 : (1 : PAM M) < (4 : PAM M) := by
          simpa using pam_nat_lt (M := M) (by decide : 1 < 4)
        rcases h3 with ⟨d, hd⟩
        refine ⟨r * d + r + d, ?_⟩
        rw [← hr, ← hd]
        ring
      simpa [mul_one, mul_comm] using h1
    exact lt_of_lt_of_le hmul (mul_four_le_of_div4 c)

theorem fstC_div4_lt {c : PAM M} (hc : 0 < c) : fstC (PAM M) (c / 4) < c :=
  lt_of_le_of_lt (fstC_le_pam _) (div4_lt_of_pos hc)

theorem sndC_div4_lt {c : PAM M} (hc : 0 < c) : sndC (PAM M) (c / 4) < c :=
  lt_of_le_of_lt (sndC_le_pam _) (div4_lt_of_pos hc)

theorem cFA_pam_eq : cFA (PAM M) = (2 : PAM M) := by
  simp [cFA, ofNatA_pam]

theorem cIA_pam_eq (a b : PAM M) : cIA (PAM M) a b = 4 * pairC (PAM M) a b + 4 := by
  simp [cIA, ofNatA_pam]

theorem cMA_pam_eq (x y : PAM M) : cMA (PAM M) x y = 4 * pairC (PAM M) x y + 6 := by
  simp [cMA, ofNatA_pam]

theorem cQA_pam_eq (x a : PAM M) : cQA (PAM M) x a = 4 * pairC (PAM M) a x + 5 := by
  simp [cQA, ofNatA_pam]

theorem cEA_pam_eq (x y : PAM M) : cEA (PAM M) x y = 4 * pairC (PAM M) x y + 7 := by
  simp [cEA, ofNatA_pam]

private theorem four_mul_add_nat_ne_zero (p : PAM M) {k : ℕ} (hk : 0 < k) :
    4 * p + (k : PAM M) ≠ 0 := by
  have hlt : 4 * p < 4 * p + (k : PAM M) := by
    simpa using pam_add_nat_lt_add (4 * p) hk
  exact ne_of_gt (lt_of_le_of_lt (zero_le_pam _) hlt)

theorem cIA_ne_zero (a b : PAM M) : cIA (PAM M) a b ≠ 0 := by
  rw [cIA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) a b) (k := 4) (by decide)

theorem cMA_ne_zero (x y : PAM M) : cMA (PAM M) x y ≠ 0 := by
  rw [cMA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) x y) (k := 6) (by decide)

theorem cQA_ne_zero (x a : PAM M) : cQA (PAM M) x a ≠ 0 := by
  rw [cQA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) a x) (k := 5) (by decide)

theorem cEA_ne_zero (x y : PAM M) : cEA (PAM M) x y ≠ 0 := by
  rw [cEA_pam_eq]; simpa using four_mul_add_nat_ne_zero (pairC (PAM M) x y) (k := 7) (by decide)

theorem cFA_ne_zero : cFA (PAM M) ≠ 0 := by
  rw [cFA_pam_eq]; simpa using pam_nat_ne (M := M) (by decide : (2 : ℕ) ≠ 0)

theorem left_le_cIA (a b : PAM M) : a ≤ cIA (PAM M) a b :=
  (leA_pam_iff _ _).mp (pa_left_le_cI pam_models_PA a b)

theorem right_le_cIA (a b : PAM M) : b ≤ cIA (PAM M) a b :=
  (leA_pam_iff _ _).mp (pa_right_le_cI pam_models_PA a b)

theorem left_le_cQA (d a : PAM M) : d ≤ cQA (PAM M) d a :=
  (leA_pam_iff _ _).mp (pa_left_le_cQ pam_models_PA d a)

theorem right_le_cQA (d a : PAM M) : a ≤ cQA (PAM M) d a :=
  (leA_pam_iff _ _).mp (pa_right_le_cQ pam_models_PA d a)

private theorem le_four_mul_self (x : PAM M) : x ≤ 4 * x := by
  have h : x * 1 ≤ x * 4 := by
    have h14 : (1 : PAM M) ≤ (4 : PAM M) := by
      simpa using natCast_le_iff.mpr (by decide : 1 ≤ 4)
    rcases h14 with ⟨d, hd⟩
    refine ⟨x * d, ?_⟩
    rw [← hd]; ring
  simpa [mul_one, mul_comm] using h

private theorem lt_four_mul_add_nat {x p : PAM M} (hx : x ≤ p) {k : ℕ} (hk : 0 < k) :
    x < 4 * p + (k : PAM M) := by
  have hlt : 4 * p < 4 * p + (k : PAM M) := by
    simpa using pam_add_nat_lt_add (4 * p) hk
  exact lt_of_le_of_lt (le_trans hx (le_four_mul_self _)) hlt

theorem left_lt_cMA (x y : PAM M) : x < cMA (PAM M) x y := by
  rw [cMA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam x y) (k := 6) (by decide)

theorem right_lt_cMA (x y : PAM M) : y < cMA (PAM M) x y := by
  rw [cMA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam x y) (k := 6) (by decide)

theorem left_lt_cQA (d a : PAM M) : d < cQA (PAM M) d a := by
  rw [cQA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam a d) (k := 5) (by decide)

theorem right_lt_cQA (d a : PAM M) : a < cQA (PAM M) d a := by
  rw [cQA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam a d) (k := 5) (by decide)

theorem left_lt_cEA (x y : PAM M) : x < cEA (PAM M) x y := by
  rw [cEA_pam_eq]; simpa using lt_four_mul_add_nat (left_le_pairC_pam x y) (k := 7) (by decide)

theorem right_lt_cEA (x y : PAM M) : y < cEA (PAM M) x y := by
  rw [cEA_pam_eq]; simpa using lt_four_mul_add_nat (right_le_pairC_pam x y) (k := 7) (by decide)

private theorem sub4_lt_self {c : PAM M} (hc : 4 ≤ c) : c - 4 < c := by
  have hadd : 4 + (c - 4) = c := add_sub_of_le_pam hc
  have hlt : c - 4 < c - 4 + 4 := by
    simpa using pam_add_nat_lt_add (c - 4) (j := 0) (k := 4) (by decide)
  calc c - 4 < c - 4 + 4 := hlt
    _ = 4 + (c - 4) := add_comm _ _
    _ = c := hadd

private theorem sub4_div4_lt {c : PAM M} (hc : 4 ≤ c) : (c - 4) / 4 < c :=
  lt_of_le_of_lt (le_trans (le_four_mul_self _) (mul_four_le_of_div4 _)) (sub4_lt_self hc)

theorem fstC_sub4_lt {c : PAM M} (hc : 4 ≤ c) : fstC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (fstC_le_pam _) (sub4_div4_lt hc)

theorem sndC_sub4_lt {c : PAM M} (hc : 4 ≤ c) : sndC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (sndC_le_pam _) (sub4_div4_lt hc)

/-! ### Connective & Substitution Helpers -/

theorem hasFreeA_all_zero {v x φ : PAM M} :
    hasFreeA v (fAllA x φ) = 0 ↔ v = x ∨ hasFreeA v φ = 0 := by
  simp only [hasFreeA_all, bAndA_zero_iff, bNotA_zero_iff, ne_eq, bEqA_zero_iff, not_not]

theorem hasFreeA_imp_zero {v φ ψ : PAM M} :
    hasFreeA v (fImpA φ ψ) = 0 ↔ hasFreeA v φ = 0 ∧ hasFreeA v ψ = 0 := by
  simp only [hasFreeA_imp, bOrA_zero_iff]

theorem hasFreeA_mem_zero {v x y : PAM M} :
    hasFreeA v (fMemA x y) = 0 ↔ v ≠ x ∧ v ≠ y := by
  simp only [hasFreeA_mem, bOrA_zero_iff, bEqA_zero_iff]

theorem hasFreeA_eq_zero {v x y : PAM M} :
    hasFreeA v (fEqA x y) = 0 ↔ v ≠ x ∧ v ≠ y := by
  simp only [hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff]

theorem hasBoundA_all_zero {v x φ : PAM M} :
    hasBoundA v (fAllA x φ) = 0 ↔ v ≠ x ∧ hasBoundA v φ = 0 := by
  simp only [hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff]

theorem hasBoundA_imp_zero {v φ ψ : PAM M} :
    hasBoundA v (fImpA φ ψ) = 0 ↔ hasBoundA v φ = 0 ∧ hasBoundA v ψ = 0 := by
  simp only [hasBoundA_imp, bOrA_zero_iff]

/-! ### Derived `NDProvA` Helpers -/

theorem ndProvA_notI {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h : NDProvA Ax (fConsA φ Γ) (fBotA M)) : NDProvA Ax Γ (fNegA φ) :=
  ndProvA_impI h

theorem ndProvA_notE {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h1 : NDProvA Ax Γ (fNegA φ)) (h2 : NDProvA Ax Γ φ) : NDProvA Ax Γ (fBotA M) :=
  ndProvA_impE h1 h2

theorem ndProvA_byContra {Ax : PAM M → Prop} {Γ φ : PAM M}
    (h : NDProvA Ax (fConsA (fNegA φ) Γ) (fBotA M)) : NDProvA Ax Γ φ :=
  ndProvA_impE (ndProvA_dne Ax Γ φ) (ndProvA_impI h)

theorem ndProvA_absurd {Ax : PAM M → Prop} {Γ φ ψ : PAM M}
    (h1 : NDProvA Ax Γ φ) (h2 : NDProvA Ax Γ (fNegA φ)) : NDProvA Ax Γ ψ :=
  ndProvA_impE (ndProvA_efq Ax Γ ψ) (ndProvA_impE h2 h1)

theorem ndProvA_topI (Ax : PAM M → Prop) (Γ : PAM M) :
    NDProvA Ax Γ (fImpA (fBotA M) (fBotA M)) :=
  ndProvA_id Ax Γ (fBotA M)

private theorem ndProvA_impTrans {Ax : PAM M → Prop} {Γ φ ψ χ : PAM M}
    (h1 : NDProvA Ax Γ (fImpA φ ψ)) (h2 : NDProvA Ax Γ (fImpA ψ χ)) :
    NDProvA Ax Γ (fImpA φ χ) :=
  ndProvA_impI (ndProvA_impE
    (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h2)
    (ndProvA_impE (ndProvA_weaken (ctxSubsetA_cons_tail _ Γ) h1)
      (ndProvA_hyp (ctxMemA_head φ Γ))))

theorem hyp0A {Ax : PAM M → Prop} {Γ a : PAM M} :
    NDProvA Ax (fConsA a Γ) a :=
  ndProvA_hyp (ctxMemA_head a Γ)

theorem hyp1A {Ax : PAM M → Prop} {Γ a b : PAM M} :
    NDProvA Ax (fConsA a (fConsA b Γ)) b :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_head b Γ))

theorem hyp2A {Ax : PAM M → Prop} {Γ a b c : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c Γ))) c :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head c Γ)))

theorem hyp3A {Ax : PAM M → Prop} {Γ a b c d : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c (fConsA d Γ)))) d :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_head d Γ))))

theorem hyp4A {Ax : PAM M → Prop} {Γ a b c d e : PAM M} :
    NDProvA Ax (fConsA a (fConsA b (fConsA c (fConsA d (fConsA e Γ))))) e :=
  ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_tail (ctxMemA_head e Γ)))))

theorem weaken1A {Ax : PAM M → Prop} {Γ a φ : PAM M}
    (d : NDProvA Ax Γ φ) : NDProvA Ax (fConsA a Γ) φ :=
  ndProvA_weaken (ctxSubsetA_cons_tail a Γ) d

private theorem weakenSkip1A {Ax : PAM M → Prop} {Γ a b φ : PAM M}
    (d : NDProvA Ax (fConsA a Γ) φ) : NDProvA Ax (fConsA a (fConsA b Γ)) φ :=
  ndProvA_weaken (fun ψ hψ ↦ by
    rw [ctxMemA_cons_iff] at hψ
    rw [ctxMemA_cons_iff, ctxMemA_cons_iff]
    rcases hψ with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ht)) d

/-! ### Exact `ZFKits` Internal Macros (`fSubA`, `fRegOnA`, `fIsHierA`, `fWFA`) -/

/-- `a ⊆ b` with binder `K` (matching `ZFKits.fSub`). -/
noncomputable def fSubA (K a b : PAM M) : PAM M :=
  fAllA K (fImpA (fMemA K a) (fMemA K b))

/-- `RegOn(h)` with binders `K..K+2` (matching `ZFKits.fRegOn`). -/
noncomputable def fRegOnA (K h : PAM M) : PAM M :=
  fAllA K (fImpA (fAndA (fSubA (K + 1) K h) (fExA (K + 1) (fMemA (K + 1) K)))
    (fExA (K + 1) (fAndA (fMemA (K + 1) K)
      (fAllA (K + 2) (fImpA (fMemA (K + 2) K) (fNegA (fMemA (K + 2) (K + 1))))))))

/-- `IsHier(h)` with binders `K..K+3` (matching `ZFKits.fIsHier`). -/
noncomputable def fIsHierA (K h : PAM M) : PAM M :=
  fAndA (fRegOnA K h)
    (fAllA K (fImpA (fMemA K h) (fAllA (K + 1) (fIffA (fMemA (K + 1) K)
      (fExA (K + 2) (fAndA (fMemA (K + 2) h)
        (fAndA (fMemA (K + 2) K) (fSubA (K + 3) (K + 1) (K + 2)))))))))

/-- `WF(x)` with binders `K..K+4` (matching `ZFKits.fWF`). -/
noncomputable def fWFA (K x : PAM M) : PAM M :=
  fExA K (fAndA (fIsHierA (K + 1) K) (fExA (K + 1) (fAndA (fMemA (K + 1) K) (fMemA x (K + 1)))))

theorem paFun_fSubA {k : ℕ} {fK fa fb : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ fSubA (fK xs) (fa xs) (fb xs)) :=
  paFun_fAllA hK (paFun_fImpA (paFun_fMemA hK ha) (paFun_fMemA hK hb))

theorem paFun_fRegOnA {k : ℕ} {fK fh : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ fRegOnA (fK xs) (fh xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  have hK2 := paFun_add hK (paFun_const 2)
  exact paFun_fAllA hK (paFun_fImpA
    (paFun_fAndA (paFun_fSubA hK1 hK hh) (paFun_fExA hK1 (paFun_fMemA hK1 hK)))
    (paFun_fExA hK1 (paFun_fAndA (paFun_fMemA hK1 hK)
      (paFun_fAllA hK2 (paFun_fImpA (paFun_fMemA hK2 hK) (paFun_fNegA (paFun_fMemA hK2 hK1)))))))

theorem paFun_fIsHierA {k : ℕ} {fK fh : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ fIsHierA (fK xs) (fh xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  have hK2 := paFun_add hK (paFun_const 2)
  have hK3 := paFun_add hK (paFun_const 3)
  exact paFun_fAndA (paFun_fRegOnA hK hh)
    (paFun_fAllA hK (paFun_fImpA (paFun_fMemA hK hh)
      (paFun_fAllA hK1 (paFun_fIffA (paFun_fMemA hK1 hK)
        (paFun_fExA hK2 (paFun_fAndA (paFun_fMemA hK2 hh)
          (paFun_fAndA (paFun_fMemA hK2 hK) (paFun_fSubA hK3 hK1 hK2))))))))

theorem paFun_fWFA {k : ℕ} {fK fx : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hx : PAFunN k fx) :
    PAFunN k (fun xs ↦ fWFA (fK xs) (fx xs)) := by
  have hK1 := paFun_add hK (paFun_const 1)
  exact paFun_fExA hK (paFun_fAndA (paFun_fIsHierA hK1 hK)
    (paFun_fExA hK1 (paFun_fAndA (paFun_fMemA hK1 hK) (paFun_fMemA hx hK1))))

theorem fWFA_usesVar {K v x : PAM M} (hxv : x ≠ v) (hx : x < K) :
    usesVarA x (fWFA K v) = 0 := by
  have h0 : x ≠ K := ne_of_lt hx
  have h1 : x ≠ K + 1 := by simpa using pam_add_comm_lt hx 1
  have h2 : x ≠ K + 2 := by simpa using pam_add_comm_lt hx 2
  have h3 : x ≠ K + 3 := by simpa using pam_add_comm_lt hx 3
  have h4 : x ≠ K + 4 := by simpa using pam_add_comm_lt hx 4
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [ne_eq, fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    usesVarA_imp, usesVarA_all, usesVarA_mem, usesVarA_bot,
    bOrA_zero_iff, bEqA_zero_iff, hxv, h0, h1, h2, h3, h4, not_false_eq_true, and_self]

theorem fWFA_hasFree {K v x : PAM M} (hxv : x ≠ v) (hx : x < K) :
    hasFreeA x (fWFA K v) = 0 :=
  hasFreeA_eq_zero_of_usesVarA (fWFA_usesVar hxv hx)

theorem fWFA_hasBound {K v x : PAM M} (hx : x < K) :
    hasBoundA x (fWFA K v) = 0 := by
  have h0 : x ≠ K := ne_of_lt hx
  have h1 : x ≠ K + 1 := by simpa using pam_add_comm_lt hx 1
  have h2 : x ≠ K + 2 := by simpa using pam_add_comm_lt hx 2
  have h3 : x ≠ K + 3 := by simpa using pam_add_comm_lt hx 3
  have h4 : x ≠ K + 4 := by simpa using pam_add_comm_lt hx 4
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [ne_eq, fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    hasBoundA_imp, hasBoundA_all, hasBoundA_mem, hasBoundA_bot,
    bOrA_zero_iff, bEqA_zero_iff, h0, h1, h2, h3, h4, not_false_eq_true, and_self]

theorem fWFA_subst_ne {K v x : PAM M} (y : PAM M) (hxv : x ≠ v) (hx : x < K) :
    substA x y (fWFA K v) = fWFA K v :=
  substA_noop (fWFA_hasFree hxv hx)

theorem fWFA_subst_self {K x : PAM M} (y : PAM M) (hx : x < K) :
    substA x y (fWFA K x) = fWFA K y := by
  have h0 : K ≠ x := ne_of_gt hx
  have h1 : K + 1 ≠ x := (by simpa using pam_add_comm_lt hx 1 : x ≠ K + 1).symm
  have h2 : K + 2 ≠ x := (by simpa using pam_add_comm_lt hx 2 : x ≠ K + 2).symm
  have h3 : K + 3 ≠ x := (by simpa using pam_add_comm_lt hx 3 : x ≠ K + 3).symm
  have h4 : K + 4 ≠ x := (by simpa using pam_add_comm_lt hx 4 : x ≠ K + 4).symm
  have h11 : K + 1 + 1 = K + 2 := by ring
  have h12 : K + 1 + 2 = K + 3 := by ring
  have h13 : K + 1 + 3 = K + 4 := by ring
  simp only [fWFA, fIsHierA, fRegOnA, fSubA, fExA, fAndA, fIffA, fNegA, h11, h12, h13,
    substA_imp, substA_all, substA_mem, substA_bot,
    ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_true]

end Helpers


section Kits

variable (M : Type) [PAStructure M] [PAModel M]

/-- Binder-base independence of `fWFA`. -/
def WFShiftStmtA : Prop :=
  ∀ (Γ K K' x : PAM M), x < K → x < K' →
    NDProvA (ZFAxA (M := M)) Γ (fIffA (fWFA K x) (fWFA K' x))

/-- Some well-founded set exists. -/
def WFNonemptyStmtA : Prop :=
  ∀ (Γ K x : PAM M), x < K → NDProvA (ZFAxA (M := M)) Γ (fExA x (fWFA K x))

/-- Well-founded sets are not self-members. -/
def WFNotSelfStmtA : Prop :=
  ∀ (Γ K x : PAM M), x < K → NDProvA (ZFAxA (M := M)) Γ (fImpA (fWFA K x) (fNegA (fMemA x x)))

/-- Elements of well-founded sets are well-founded. -/
def WFElemStmtA : Prop :=
  ∀ (Γ K x y : PAM M), x < K → y < K → x ≠ y →
    NDProvA (ZFAxA (M := M)) Γ (fImpA (fWFA K x) (fImpA (fMemA y x) (fWFA K y)))

/-- Bundle of the `Stages` statements used by the internal CGB2 → ZF compiler. -/
structure StagesKitA : Prop where
  shift : WFShiftStmtA M
  nonempty : WFNonemptyStmtA M
  notSelf : WFNotSelfStmtA M
  elem : WFElemStmtA M

/-- `ψ(u, p) := ψ[d := u][h := p]`. -/
noncomputable def psi2A {M : Type} [PAStructure M] [PAModel M]
    (ψ : PAM M) (d h u p : PAM M) : PAM M :=
  substA h p (substA d u ψ)

/-- Internal `hullClos` matching `ZFKits.hullClos`. -/
noncomputable def hullClosA {M : Type} [PAStructure M] [PAModel M]
    (K ψ d h C u p w : PAM M) : PAM M :=
  fAllA u (fImpA (fWFA K u) (fImpA (fMemA u C)
    (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p)))
      (fAllA p (fImpA (fWFA K p) (fImpA (fSubA K p u)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p)))))))))))

/-- Internal `hullSeed` matching `ZFKits.hullSeed`. -/
noncomputable def hullSeedA {M : Type} [PAStructure M] [PAModel M]
    (K ψ d C w : PAM M) : PAM M :=
  fImpA (fExA w (fAndA (fWFA K w) (substA d w ψ)))
    (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ))))

/-- Internal `HullWFStmt` matching `ZFKits.HullWFStmt`. -/
def HullWFStmtA : Prop :=
  ∀ (Γ K ψ d h C u p w : PAM M),
    freshVarA ψ ≤ K → d < K → h < K → C < K → u < K → p < K → w < K →
    d ≠ h → C ≠ d → C ≠ h → C ≠ u → C ≠ p → C ≠ w → u ≠ p → u ≠ w → p ≠ w →
    u ≠ d → u ≠ h → p ≠ d → p ≠ h → w ≠ d → w ≠ h →
    usesVarA C ψ = 0 → usesVarA u ψ = 0 → usesVarA p ψ = 0 → usesVarA w ψ = 0 →
    hasBoundA d ψ = 0 → hasBoundA h ψ = 0 →
    NDProvA (ZFAxA (M := M)) Γ (fWFA K h) →
    NDProvA (ZFAxA (M := M)) Γ
      (fExA C (fAndA (fWFA K C) (fAndA (hullClosA K ψ d h C u p w) (hullSeedA K ψ d C w))))

end Kits

end OpenTuring.Theory.ZF.ORear.Internal
