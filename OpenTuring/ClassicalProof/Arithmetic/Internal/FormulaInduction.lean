/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Numerals
public import OpenTuring.ClassicalProof.Arithmetic.Internal.HilbertCombinators

/-! Induction, occurrence and pure membership on internal codes. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model

section RawCodes

variable {M : Type*} [PAStructure M] [PAModel M]

private theorem rc_fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

private theorem rc_sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

private theorem rc_paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

private theorem rc_paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

private theorem rc_fstC_pairC (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

private theorem rc_sndC_pairC (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

private theorem rc_fstC_le (z : PAM M) : fstC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_fstC_le pam_models_PA z)

private theorem rc_sndC_le (z : PAM M) : sndC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_sndC_le pam_models_PA z)

private theorem rc_le_four_mul_self (x : PAM M) : x ≤ 4 * x := by
  have h : x * 1 ≤ x * 4 := by
    have h14 : (1 : PAM M) ≤ (4 : PAM M) := by
      simpa using natCast_le_iff.mpr (by decide : 1 ≤ 4)
    rcases h14 with ⟨d, hd⟩
    refine ⟨x * d, ?_⟩
    rw [← hd]; ring
  simpa [mul_one, mul_comm] using h

private theorem rc_mul_four_le_of_div4 (c : PAM M) : 4 * (c / 4) ≤ c := by
  have hdm := div_add_mod_pam c (4 : PAM M)
  have hle : 4 * (c / 4) ≤ 4 * (c / 4) + c % 4 := le_add_right_pam (4 * (c / 4)) (c % 4)
  rwa [hdm] at hle

private theorem rc_sub4_lt_self {c : PAM M} (hc : 4 ≤ c) : c - 4 < c := by
  have hadd : 4 + (c - 4) = c := add_sub_of_le_pam hc
  have hlt : c - 4 < c - 4 + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff.mpr (by decide : 0 < 4)) (c - 4)
  calc c - 4 < c - 4 + 4 := hlt
    _ = 4 + (c - 4) := add_comm _ _
    _ = c := hadd

private theorem rc_sub4_div4_lt {c : PAM M} (hc : 4 ≤ c) : (c - 4) / 4 < c :=
  lt_of_le_of_lt (le_trans (rc_le_four_mul_self _) (rc_mul_four_le_of_div4 _)) (rc_sub4_lt_self hc)

theorem fstC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : fstC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (rc_fstC_le _) (rc_sub4_div4_lt hc)

theorem sndC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : sndC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (rc_sndC_le _) (rc_sub4_div4_lt hc)

private theorem rc_mod4_cases (c : PAM M) :
    c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
  have h4pos : (0 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 0 < 4)
  have hlt : c % 4 < (4 : PAM M) := mod_lt_pam c h4pos
  by_cases h0 : c % 4 = 0
  · exact Or.inl h0
  · have h1le : (1 : PAM M) ≤ c % 4 := by
      have hpos : 0 < c % 4 := lt_of_le_of_ne (zero_le_pam _) (Ne.symm h0)
      rcases hpos with ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; ring⟩
    by_cases h1 : c % 4 = 1
    · exact Or.inr (Or.inl h1)
    · have h2le : (2 : PAM M) ≤ c % 4 := by
        have hlt1 : (1 : PAM M) < c % 4 := lt_of_le_of_ne h1le (Ne.symm h1)
        rcases hlt1 with ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; ring⟩
      by_cases h2 : c % 4 = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · have h3le : (3 : PAM M) ≤ c % 4 := by
          have hlt2 : (2 : PAM M) < c % 4 := lt_of_le_of_ne h2le (Ne.symm h2)
          rcases hlt2 with ⟨k, hk⟩
          exact ⟨k, by rw [← hk]; ring⟩
        have hlt3 : c % 4 < (3 : PAM M) + 1 := by
          simpa [show (3 : PAM M) + 1 = 4 by ring] using hlt
        exact Or.inr (Or.inr (Or.inr (le_antisymm (lt_add_one_iff_le.mp hlt3) h3le)))

private theorem rc_mod4_ne {a b : ℕ} (hab : a ≠ b) {x : PAM M}
    (ha : x = (a : PAM M)) (hb : x = (b : PAM M)) : False :=
  hab (natCast_inj_pam.mp (ha.symm.trans hb))

private theorem rc_code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

theorem cIA_pam_eqR (a b : PAM M) : cIA (PAM M) a b = 4 * pairC (PAM M) a b + 4 := by
  simp [cIA, ofNatA_pam]

theorem cQA_pam_eqR (x a : PAM M) : cQA (PAM M) x a = 4 * pairC (PAM M) a x + 5 := by
  simp [cQA, ofNatA_pam]

theorem cMA_pam_eqR (x y : PAM M) : cMA (PAM M) x y = 4 * pairC (PAM M) x y + 6 := by
  simp [cMA, ofNatA_pam]

theorem cEA_pam_eqR (x y : PAM M) : cEA (PAM M) x y = 4 * pairC (PAM M) x y + 7 := by
  simp [cEA, ofNatA_pam]

theorem cFA_pam_eqR : cFA (PAM M) = (2 : PAM M) := by
  simp [cFA, ofNatA_pam]

private theorem rc_lt4 (n : ℕ) (h : n < 4) : ((n : ℕ) : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

private theorem rc_dec_cI (a b : PAM M) :
    4 ≤ cIA (PAM M) a b ∧ (cIA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cIA (PAM M) a b - 4) % 4 = 0 :=
  rc_code_div_mod (by rw [cIA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 0 (by decide))

private theorem rc_dec_cQ (x a : PAM M) :
    4 ≤ cQA (PAM M) x a ∧ (cQA (PAM M) x a - 4) / 4 = pairC (PAM M) a x ∧
      (cQA (PAM M) x a - 4) % 4 = 1 :=
  rc_code_div_mod (by rw [cQA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 1 (by decide))

private theorem rc_dec_cM (a b : PAM M) :
    4 ≤ cMA (PAM M) a b ∧ (cMA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cMA (PAM M) a b - 4) % 4 = 2 :=
  rc_code_div_mod (by rw [cMA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 2 (by decide))

private theorem rc_dec_cE (a b : PAM M) :
    4 ≤ cEA (PAM M) a b ∧ (cEA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cEA (PAM M) a b - 4) % 4 = 3 :=
  rc_code_div_mod (by rw [cEA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 3 (by decide))

/-- Every code `≥ 4` is exactly one of `cIA`, `cQA`, `cMA`, `cEA` of its unpaired components. -/
theorem code_casesA {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 ∧ c = cIA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 1 ∧ c = cQA (PAM M) (sndC (PAM M) ((c - 4) / 4)) (fstC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 2 ∧ c = cMA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) ∨
    ((c - 4) % 4 = 3 ∧ c = cEA (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4))) :=
      by
  have hre : pairC (PAM M) (fstC (PAM M) ((c - 4) / 4)) (sndC (PAM M) ((c - 4) / 4)) =
    (c - 4) / 4 :=
    pa_pairC_unpairC pam_models_PA _
  have hdm : 4 * ((c - 4) / 4) + (c - 4) % 4 = c - 4 := div_add_mod_pam (c - 4) 4
  have hc' : c - 4 + 4 = c := by rw [add_comm]; exact add_sub_of_le_pam hc
  have hcq : c = 4 * ((c - 4) / 4) + (c - 4) % 4 + 4 := by
    calc c = c - 4 + 4 := hc'.symm
      _ = 4 * ((c - 4) / 4) + (c - 4) % 4 + 4 := by rw [hdm]
  rcases rc_mod4_cases (c - 4) with h0 | h1 | h2 | h3
  · refine Or.inl ⟨h0, ?_⟩
    rw [cIA_pam_eqR, hre]
    rw [h0] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rw [cQA_pam_eqR, hre]
    rw [h1] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩))
    rw [cMA_pam_eqR, hre]
    rw [h2] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_⟩))
    rw [cEA_pam_eqR, hre]
    rw [h3] at hcq
    generalize (c - 4) / 4 = q at hcq ⊢
    exact hcq.trans (by ring)

/-- Structural induction over codes (atoms `< 4` and the four tags), for definable predicates. -/
theorem codeA_induction {P : PAM M → Prop} (hP : PADef1 P)
    (hatom : ∀ c : PAM M, c < 4 → P c)
    (hI : ∀ a b : PAM M, P a → P b → P (cIA (PAM M) a b))
    (hQ : ∀ x a : PAM M, P a → P (cQA (PAM M) x a))
    (hM : ∀ a b : PAM M, P (cMA (PAM M) a b))
    (hE : ∀ a b : PAM M, P (cEA (PAM M) a b)) (c : PAM M) : P c := by
  refine strong_ind1 hP (fun c ih ↦ ?_) c
  by_cases hc : c < 4
  · exact hatom c hc
  · have hc4 : 4 ≤ c := le_of_not_gt hc
    have i1 := ih _ (fstC_sub4_ltR hc4)
    have i2 := ih _ (sndC_sub4_ltR hc4)
    rcases code_casesA hc4 with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]; exact hI _ _ i1 i2
    · rw [he]; exact hQ _ _ i1
    · rw [he]; exact hM _ _
    · rw [he]; exact hE _ _

/-! ### `cPureMemA`: pure-`{M'}` codes (no `E` tag; atoms only `0` and `cF = 2`) -/

def cPureMemStep (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (c < 4 ∧ res = if c = 0 then 1 else if c = 2 then 1 else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 0 ∧ ∃ r₁ r₂ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ L (sndC (PAM M) ((c - 4) / 4)) 0 r₂ ∧
    res = if r₁ = 1 then r₂ else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 1 ∧ ∃ r₁ : PAM M, L (fstC (PAM M) ((c - 4) / 4)) 0 r₁ ∧ res = r₁) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 2 ∧ res = 1) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 3 ∧ res = 0)

theorem cPureMemStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : cPureMemStep L₁ c arg res) : cPureMemStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hm0, r₁, r₂, hl1, hl2, hr⟩ | ⟨hc, hm1, r₁, hl1, hr⟩ | h2 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hc, hm0, r₁, r₂,
      hm _ _ _ (fstC_sub4_ltR hc) hl1, hm _ _ _ (sndC_sub4_ltR hc) hl2, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hm1, r₁, hm _ _ _ (fstC_sub4_ltR hc) hl1, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

noncomputable def cPureMemSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cPureMemStep
  mono := cPureMemStep_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, hm0, a₁, b₁, hl11, hl12, hr1⟩ | ⟨hc, hm1, a₁, hl11, hr1⟩ |
        ⟨hc, hm2, hr1⟩ | ⟨hc, hm3, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', hm0', a₂, b₂, hl21, hl22, hr2⟩ | ⟨hc', hm1', a₂, hl21,
      hr2⟩ |
        ⟨hc', hm2', hr2⟩ | ⟨hc', hm3', hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndC_sub4_ltR hc) hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using hm0'))
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      rw [hr1, hr2, ha]
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using hm1'))
    · exact hr1.trans hr2.symm
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using hm2'))
    · exact hr1.trans hr2.symm
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4))
      (paDef_eq hfr (paFun_ite (paDef_eq hfc (paFun_const 0)) (paFun_const 1)
        (paFun_ite (paDef_eq hfc (paFun_const 2)) (paFun_const 1) (paFun_const 0))))
    have hdI := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 0))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_ite (paDef_eq (paFun_proj (Fin.last 3).castSucc) (paFun_const 1))
              (paFun_proj (Fin.last 4)) (paFun_const 0))))))))
    have hdQ := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 1))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken hp1)
          (paFun_const 0) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr) (paFun_proj (Fin.last 3))))))
    have hdM := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 2))
      (paDef_eq hfr (paFun_const 1)))
    have hdE := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 3))
      (paDef_eq hfr (paFun_const 0)))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [cPureMemStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 (paDef_or hdI (paDef_or hdQ (paDef_or hdM hdE))))
  step_ex c arg ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg
          (if c = 0 then 1 else if c = 2 then 1 else 0) (Or.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hcpos : 4 ≤ c := le_of_not_gt hc0
      rcases rc_mod4_cases (c - 4) with hm0 | hm1 | hm2 | hm3
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) 0
        obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndC (PAM M) ((c - 4) / 4)) (sndC_sub4_ltR hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend2 (Step := cPureMemStep) cPureMemStep_mono ht1 hl1 ht2 hl2 c arg
            (if r1 = 1 then r2 else 0) (fstC_sub4_ltR hcpos) (sndC_sub4_ltR hcpos)
            (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨hcpos, hm0, r1, r2, l1, l2, rfl⟩))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) 0
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := cPureMemStep) cPureMemStep_mono ht1 hl1 c arg
            r1 (fstC_sub4_ltR hcpos)
            (fun _ l1 ↦ Or.inr (Or.inr (Or.inl ⟨hcpos, hm1, r1, l1, rfl⟩)))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg 1
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcpos, hm2, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cPureMemStep) cPureMemStep_mono c arg 0
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcpos, hm3, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- `cPureMemA c = 1` iff `c` is a pure-`{M'}` code (mirrors `OpenTuring.ClassicalProof.Named.cPureMem`). -/
noncomputable def cPureMemA (c : PAM M) : PAM M :=
  (cPureMemSpec M).eval c 0

theorem paFun_cPureMemA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cPureMemA (fc xs)) :=
  (cPureMemSpec M).paFun_app hc (paFun_const 0)

private theorem cPureMemA_spec_lt4 {c : PAM M} (hc : c < 4) :
    cPureMemA c = if c = 0 then 1 else if c = 2 then 1 else 0 := by
  have h := (cPureMemSpec M).spec c 0
  unfold cPureMemA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)

private theorem cPureMemA_pos_eq {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 → cPureMemA c = if cPureMemA (fstC (PAM M) ((c - 4) / 4)) = 1
      then cPureMemA (sndC (PAM M) ((c - 4) / 4)) else 0) ∧
    ((c - 4) % 4 = 1 → cPureMemA c = cPureMemA (fstC (PAM M) ((c - 4) / 4))) ∧
    ((c - 4) % 4 = 2 → cPureMemA c = 1) ∧
    ((c - 4) % 4 = 3 → cPureMemA c = 0) := by
  have h := (cPureMemSpec M).spec c 0
  unfold cPureMemA at h ⊢
  rcases h with ⟨hc0, _⟩ | ⟨_, hm0, r₁, r₂, ⟨_, hr1⟩, ⟨_, hr2⟩, hres⟩ |
      ⟨_, hm1, r₁, ⟨_, hr1⟩, hres⟩ | ⟨_, hm2, hres⟩ | ⟨_, hm3, hres⟩
  · exact absurd hc0 (not_lt_of_ge hc)
  · refine ⟨fun _ ↦ by rw [hres, hr1, hr2], ?_, ?_, ?_⟩
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using h3))
  · refine ⟨?_, fun _ ↦ by rw [hres, hr1], ?_, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using h0))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using h3))
  · refine ⟨?_, ?_, fun _ ↦ hres, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using h1))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using h3))
  · refine ⟨?_, ?_, ?_, fun _ ↦ hres⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using h2))

theorem cPureMemA_cIA_eq (a b : PAM M) :
    cPureMemA (cIA (PAM M) a b) = if cPureMemA a = 1 then cPureMemA b else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cI a b
  have h := (cPureMemA_pos_eq hc).1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cPureMemA_cIA (a b : PAM M) :
    cPureMemA (cIA (PAM M) a b) = 1 ↔ cPureMemA a = 1 ∧ cPureMemA b = 1 := by
  rw [cPureMemA_cIA_eq]
  by_cases ha : cPureMemA a = 1
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right ha]
    exact ⟨fun h ↦ absurd h.symm one_ne_zero_pam, fun h ↦ absurd h.1 ha⟩

theorem cPureMemA_cQA (x a : PAM M) : cPureMemA (cQA (PAM M) x a) = cPureMemA a := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cQ x a
  have h := (cPureMemA_pos_eq hc).2.1 hr
  rwa [hq, rc_fstC_pairC] at h

theorem cPureMemA_cMA (a b : PAM M) : cPureMemA (cMA (PAM M) a b) = 1 := by
  obtain ⟨hc, _, hr⟩ := rc_dec_cM a b
  exact (cPureMemA_pos_eq hc).2.2.1 hr

theorem cPureMemA_cEA (a b : PAM M) : cPureMemA (cEA (PAM M) a b) = 0 := by
  obtain ⟨hc, _, hr⟩ := rc_dec_cE a b
  exact (cPureMemA_pos_eq hc).2.2.2 hr

theorem cPureMemA_zero : cPureMemA (0 : PAM M) = 1 := by
  rw [cPureMemA_spec_lt4 (by simpa using rc_lt4 (M := M) 0 (by decide)), ite_eq_left rfl]

theorem cPureMemA_cFA : cPureMemA (cFA (PAM M)) = 1 := by
  have h20 : (2 : PAM M) ≠ 0 := by simpa using PAM.natCast_ne (M := M) (by decide : (2 : ℕ) ≠ 0)
  rw [cFA_pam_eqR, cPureMemA_spec_lt4 (by simpa using rc_lt4 (M := M) 2 (by decide)),
    ite_eq_right h20,
    ite_eq_left rfl]

theorem cPureMemA_lt4 {c : PAM M} (hc : c < 4) (hp : cPureMemA c = 1) : c = 0 ∨ c = 2 := by
  rw [cPureMemA_spec_lt4 hc] at hp
  by_cases h0 : c = 0
  · exact Or.inl h0
  · rw [ite_eq_right h0] at hp
    by_cases h2 : c = 2
    · exact Or.inr h2
    · rw [ite_eq_right h2] at hp; exact absurd hp.symm one_ne_zero_pam

/-! ### `cUsesVarA v c`: variable occurrence on raw codes (`0` = unused) -/

def cUsesVarStep (L : PAM M → PAM M → PAM M → Prop) (c v res : PAM M) : Prop :=
  (c < 4 ∧ res = 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 0 ∧ ∃ r₁ r₂ : PAM M,
    L (fstC (PAM M) ((c - 4) / 4)) v r₁ ∧ L (sndC (PAM M) ((c - 4) / 4)) v r₂ ∧
    res = if r₁ = 0 then r₂ else 1) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 1 ∧ ∃ r₁ : PAM M, L (fstC (PAM M) ((c - 4) / 4)) v r₁ ∧
    res = if v = sndC (PAM M) ((c - 4) / 4) then 1 else r₁) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 2 ∧
    res = if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
      1 else 0) ∨
  (4 ≤ c ∧ (c - 4) % 4 = 3 ∧
    res = if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
      1 else 0)

theorem cUsesVarStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : cUsesVarStep L₁ c arg res) : cUsesVarStep L₂ c arg res := by
  rcases h with h0 | ⟨hc, hm0, r₁, r₂, hl1, hl2, hr⟩ | ⟨hc, hm1, r₁, hl1, hr⟩ | h2 | h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hc, hm0, r₁, r₂,
      hm _ _ _ (fstC_sub4_ltR hc) hl1, hm _ _ _ (sndC_sub4_ltR hc) hl2, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hm1, r₁, hm _ _ _ (fstC_sub4_ltR hc) hl1, hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

noncomputable def cUsesVarSpec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := cUsesVarStep
  mono := cUsesVarStep_mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨hc0, hr1⟩ | ⟨hc, hm0, a₁, b₁, hl11, hl12, hr1⟩ | ⟨hc, hm1, a₁, hl11, hr1⟩ |
        ⟨hc, hm2, hr1⟩ | ⟨hc, hm3, hr1⟩ <;>
    rcases hs2 with ⟨hc0', hr2⟩ | ⟨hc', hm0', a₂, b₂, hl21, hl22, hr2⟩ | ⟨hc', hm1', a₂, hl21,
      hr2⟩ |
        ⟨hc', hm2', hr2⟩ | ⟨hc', hm3', hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0 (not_lt_of_ge hc')
    · exact absurd hc0' (not_lt_of_ge hc)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      have hb : b₁ = b₂ := hdet _ _ _ _ (sndC_sub4_ltR hc) hl12 hl22
      rw [hr1, hr2, ha, hb]
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using hm0'))
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fstC_sub4_ltR hc) hl11 hl21
      rw [hr1, hr2, ha]
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using hm2'))
    · exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using hm1'))
    · exact hr1.trans hr2.symm
    · exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using hm3'))
    · exact absurd hc0' (not_lt_of_ge hc)
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using hm0'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using hm1'))
    · exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using hm2'))
    · exact hr1.trans hr2.symm
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4)) (paDef_eq hfr (paFun_const 0))
    have hdI := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 0))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_weaken (paFun_weaken hfk)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (paFun_ite (paDef_eq (paFun_proj (Fin.last 3).castSucc) (paFun_const 0))
              (paFun_proj (Fin.last 4)) (paFun_const 1))))))))
    have hdQ := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 1))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken hp1)
          (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_ite (paDef_eq (paFun_weaken hfk) (paFun_weaken hp2))
            (paFun_const 1) (paFun_proj (Fin.last 3)))))))
    have hdM := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 2))
      (paDef_eq hfr (paFun_ite (paDef_eq hfk hp1) (paFun_const 1)
        (paFun_ite (paDef_eq hfk hp2) (paFun_const 1) (paFun_const 0)))))
    have hdE := paDef_and hcpos (paDef_and (paDef_eq hmod (paFun_const 3))
      (paDef_eq hfr (paFun_ite (paDef_eq hfk hp1) (paFun_const 1)
        (paFun_ite (paDef_eq hfk hp2) (paFun_const 1) (paFun_const 0)))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [cUsesVarStep, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 (paDef_or hdI (paDef_or hdQ (paDef_or hdM hdE))))
  step_ex c v ih := by
    by_cases hc0 : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v 0 (Or.inl ⟨hc0, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have hcpos : 4 ≤ c := le_of_not_gt hc0
      rcases rc_mod4_cases (c - 4) with hm0 | hm1 | hm2 | hm3
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) v
        obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (sndC (PAM M) ((c - 4) / 4)) (sndC_sub4_ltR hcpos) v
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend2 (Step := cUsesVarStep) cUsesVarStep_mono ht1 hl1 ht2 hl2 c v
            (if r1 = 0 then r2 else 1) (fstC_sub4_ltR hcpos) (sndC_sub4_ltR hcpos)
            (fun _ l1 l2 ↦ Or.inr (Or.inl ⟨hcpos, hm0, r1, r2, l1, l2, rfl⟩))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fstC (PAM M) ((c - 4) / 4)) (fstC_sub4_ltR hcpos) v
        obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_extend1 (Step := cUsesVarStep) cUsesVarStep_mono ht1 hl1 c v
            (if v = sndC (PAM M) ((c - 4) / 4) then 1 else r1) (fstC_sub4_ltR hcpos)
            (fun _ l1 ↦ Or.inr (Or.inr (Or.inl ⟨hcpos, hm1, r1, l1, rfl⟩)))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v
            (if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
              1 else 0)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcpos, hm2, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩
      · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
          treeTrace_singleton (Step := cUsesVarStep) cUsesVarStep_mono c v
            (if v = fstC (PAM M) ((c - 4) / 4) then 1 else if v = sndC (PAM M) ((c - 4) / 4) then
              1 else 0)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcpos, hm3, rfl⟩))))
        exact ⟨n, a, d, res, htr, hb⟩

/-- `cUsesVarA v c = 0` iff the variable `v` does not occur in the raw code `c`
(`OpenTuring.ClassicalProof.Named.cUsesVar`). -/
noncomputable def cUsesVarA (v c : PAM M) : PAM M :=
  (cUsesVarSpec M).eval c v

theorem paFun_cUsesVarA {k : ℕ} {fv fc : (Fin k → PAM M) → PAM M}
    (hv : PAFunN k fv) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cUsesVarA (fv xs) (fc xs)) :=
  (cUsesVarSpec M).paFun_app hc hv

theorem cUsesVarA_lt4 (v : PAM M) {c : PAM M} (hc : c < 4) : cUsesVarA v c = 0 := by
  have h := (cUsesVarSpec M).spec c v
  unfold cUsesVarA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)
  · exact absurd hc (not_lt_of_ge hpos)

private theorem cUsesVarA_pos_eq (v : PAM M) {c : PAM M} (hc : 4 ≤ c) :
    ((c - 4) % 4 = 0 → cUsesVarA v c = if cUsesVarA v (fstC (PAM M) ((c - 4) / 4)) = 0
      then cUsesVarA v (sndC (PAM M) ((c - 4) / 4)) else 1) ∧
    ((c - 4) % 4 = 1 → cUsesVarA v c = if v = sndC (PAM M) ((c - 4) / 4) then 1
      else cUsesVarA v (fstC (PAM M) ((c - 4) / 4))) ∧
    ((c - 4) % 4 = 2 → cUsesVarA v c = if v = fstC (PAM M) ((c - 4) / 4) then 1
      else if v = sndC (PAM M) ((c - 4) / 4) then 1 else 0) ∧
    ((c - 4) % 4 = 3 → cUsesVarA v c = if v = fstC (PAM M) ((c - 4) / 4) then 1
      else if v = sndC (PAM M) ((c - 4) / 4) then 1 else 0) := by
  have h := (cUsesVarSpec M).spec c v
  unfold cUsesVarA at h ⊢
  rcases h with ⟨hc0, _⟩ | ⟨_, hm0, r₁, r₂, ⟨_, hr1⟩, ⟨_, hr2⟩, hres⟩ |
      ⟨_, hm1, r₁, ⟨_, hr1⟩, hres⟩ | ⟨_, hm2, hres⟩ | ⟨_, hm3, hres⟩
  · exact absurd hc0 (not_lt_of_ge hc)
  · refine ⟨fun _ ↦ by rw [hres, hr1, hr2], ?_, ?_, ?_⟩
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 1) (by simpa using hm0) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 2) (by simpa using hm0) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 0 ≠ 3) (by simpa using hm0) (by simpa using h3))
  · refine ⟨?_, fun _ ↦ by rw [hres, hr1], ?_, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 0) (by simpa using hm1) (by simpa using h0))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 2) (by simpa using hm1) (by simpa using h2))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 1 ≠ 3) (by simpa using hm1) (by simpa using h3))
  · refine ⟨?_, ?_, fun _ ↦ hres, ?_⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 0) (by simpa using hm2) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 1) (by simpa using hm2) (by simpa using h1))
    · intro h3
      exact False.elim (rc_mod4_ne (by decide : 2 ≠ 3) (by simpa using hm2) (by simpa using h3))
  · refine ⟨?_, ?_, ?_, fun _ ↦ hres⟩
    · intro h0
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 0) (by simpa using hm3) (by simpa using h0))
    · intro h1
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 1) (by simpa using hm3) (by simpa using h1))
    · intro h2
      exact False.elim (rc_mod4_ne (by decide : 3 ≠ 2) (by simpa using hm3) (by simpa using h2))

theorem cUsesVarA_cIA_eq (v a b : PAM M) :
    cUsesVarA v (cIA (PAM M) a b) = if cUsesVarA v a = 0 then cUsesVarA v b else 1 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cI a b
  have h := (cUsesVarA_pos_eq v hc).1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cQA_eq (v x a : PAM M) :
    cUsesVarA v (cQA (PAM M) x a) = if v = x then 1 else cUsesVarA v a := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cQ x a
  have h := (cUsesVarA_pos_eq v hc).2.1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cMA_eq (v a b : PAM M) :
    cUsesVarA v (cMA (PAM M) a b) = if v = a then 1 else if v = b then 1 else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cM a b
  have h := (cUsesVarA_pos_eq v hc).2.2.1 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cEA_eq (v a b : PAM M) :
    cUsesVarA v (cEA (PAM M) a b) = if v = a then 1 else if v = b then 1 else 0 := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cE a b
  have h := (cUsesVarA_pos_eq v hc).2.2.2 hr
  rwa [hq, rc_fstC_pairC, rc_sndC_pairC] at h

theorem cUsesVarA_cIA (v a b : PAM M) :
    cUsesVarA v (cIA (PAM M) a b) = 0 ↔ cUsesVarA v a = 0 ∧ cUsesVarA v b = 0 := by
  rw [cUsesVarA_cIA_eq]
  by_cases ha : cUsesVarA v a = 0
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd h.1 ha⟩

theorem cUsesVarA_cQA (v x a : PAM M) :
    cUsesVarA v (cQA (PAM M) x a) = 0 ↔ v ≠ x ∧ cUsesVarA v a = 0 := by
  rw [cUsesVarA_cQA_eq]
  by_cases hx : v = x
  · rw [ite_eq_left hx]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hx h.1⟩
  · rw [ite_eq_right hx]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

theorem cUsesVarA_cMA (v a b : PAM M) :
    cUsesVarA v (cMA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b := by
  rw [cUsesVarA_cMA_eq]
  by_cases ha : v = a
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd ha h.1⟩
  · rw [ite_eq_right ha]
    by_cases hb : v = b
    · rw [ite_eq_left hb]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hb h.2⟩
    · rw [ite_eq_right hb]; exact ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ rfl⟩

theorem cUsesVarA_cEA (v a b : PAM M) :
    cUsesVarA v (cEA (PAM M) a b) = 0 ↔ v ≠ a ∧ v ≠ b := by
  rw [cUsesVarA_cEA_eq]
  by_cases ha : v = a
  · rw [ite_eq_left ha]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd ha h.1⟩
  · rw [ite_eq_right ha]
    by_cases hb : v = b
    · rw [ite_eq_left hb]; exact ⟨fun h ↦ absurd h one_ne_zero_pam, fun h ↦ absurd hb h.2⟩
    · rw [ite_eq_right hb]; exact ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ rfl⟩

theorem cUsesVarA_cFA (v : PAM M) : cUsesVarA v (cFA (PAM M)) = 0 :=
  cUsesVarA_lt4 v (by rw [cFA_pam_eqR]; simpa using rc_lt4 (M := M) 2 (by decide))

theorem cUsesVarA_zero (v : PAM M) : cUsesVarA v 0 = 0 :=
  cUsesVarA_lt4 v (by simpa using rc_lt4 (M := M) 0 (by decide))

theorem left_lt_cIP (a b : PAM M) : a < cIA (PAM M) a b := by
  rw [cIA_pam_eqR]
  have hle : a ≤ 4 * pairC (PAM M) a b :=
    le_trans ((leA_pam_iff _ _).mp (pa_left_le_pairC pam_models_PA a b)) (rc_le_four_mul_self _)
  have h4 : 4 * pairC (PAM M) a b < 4 * pairC (PAM M) a b + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr
      (by decide : 0 < 4)) (4 * pairC (PAM M) a b)
  exact lt_of_le_of_lt hle h4

theorem right_lt_cIP (a b : PAM M) : b < cIA (PAM M) a b := by
  rw [cIA_pam_eqR]
  have hle : b ≤ 4 * pairC (PAM M) a b :=
    le_trans ((leA_pam_iff _ _).mp (pa_right_le_pairC pam_models_PA a b)) (rc_le_four_mul_self _)
  have h4 : 4 * pairC (PAM M) a b < 4 * pairC (PAM M) a b + 4 := by
    simpa using add_lt_add_left_pam (natCast_lt_iff (M := M).mpr
      (by decide : 0 < 4)) (4 * pairC (PAM M) a b)
  exact lt_of_le_of_lt hle h4

/-- A raw code never uses a variable `≥` itself. -/
theorem cUsesVarA_of_le {v c : PAM M} (h : c ≤ v) : cUsesVarA v c = 0 := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ ∀ v₀ : PAM M, c₀ ≤ v₀ → cUsesVarA v₀ c₀ = 0) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ xs 0 ≤ xs 1 → cUsesVarA (xs 1) (xs 0) = 0) :=
      paDef_imp (paDef_le (paFun_proj 0) (paFun_proj 1))
        (paDef_eq (paFun_cUsesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine codeA_induction hdef ?_ ?_ ?_ ?_ ?_ c v h
  · intro c hc v₀ _; exact cUsesVarA_lt4 v₀ hc
  · intro a b iha ihb v₀ hv
    exact (cUsesVarA_cIA _ _ _).mpr ⟨iha v₀ (le_trans (le_of_lt (left_lt_cIP a b)) hv),
      ihb v₀ (le_trans (le_of_lt (right_lt_cIP a b)) hv)⟩
  · intro x a iha v₀ hv
    exact (cUsesVarA_cQA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (right_lt_cQP x a) hv),
      iha v₀ (le_trans (le_of_lt (body_lt_cQP x a)) hv)⟩
  · intro a b v₀ hv
    exact (cUsesVarA_cMA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (left_lt_cMP a b) hv),
      ne_of_gt (lt_of_lt_of_le (right_lt_cMP a b) hv)⟩
  · intro a b v₀ hv
    exact (cUsesVarA_cEA _ _ _).mpr ⟨ne_of_gt (lt_of_lt_of_le (left_lt_cEP a b) hv),
      ne_of_gt (lt_of_lt_of_le (right_lt_cEP a b) hv)⟩

theorem lt_of_cUsesVarA {v c : PAM M} (h : cUsesVarA v c ≠ 0) : v < c := by
  by_contra hvc
  exact h (cUsesVarA_of_le (le_of_not_gt hvc))

end RawCodes

end OpenTuring.ClassicalProof.Arithmetic.Internal
