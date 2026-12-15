/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Models
public import OpenTuring.Calculus.CGB2.Internal.Operations

/-! The offset-four CGB2 code in an arbitrary PA model. The four values below
four are reserved for the consumer. A composite stores a Cantor pair and a tag;
in particular the quantifier stores its body first, then the bound variable. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model

variable {M : Type*} [PAStructure M] [PAModel M]

namespace CGB2Code

theorem paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  .ofFinite ((pa_definableFun1_fstC (pam_models_PA (M := M))).comp hf.toFinite)

theorem paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  .ofFinite ((pa_definableFun1_sndC (pam_models_PA (M := M))).comp hf.toFinite)

theorem fstC_pairC (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

theorem sndC_pairC (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

theorem fstC_le (z : PAM M) : fstC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_fstC_le pam_models_PA z)

theorem sndC_le (z : PAM M) : sndC (PAM M) z ≤ z :=
  (leA_pam_iff _ _).mp (pa_sndC_le pam_models_PA z)

theorem mul_four_le_of_div4 (c : PAM M) : 4 * (c / 4) ≤ c := by
  exact le_of_le_of_eq (le_add_right_pam _ _) (div_add_mod_pam c 4)

theorem lt4 (n : ℕ) (h : n < 4) : (n : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

theorem mod4_cases (c : PAM M) :
    c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
  have h : c % 4 < ((4 : ℕ) : PAM M) := by
    simpa using mod_lt_pam c (show (0 : PAM M) < 4 by simpa using lt4 (M := M) 0 (by decide))
  obtain ⟨k, hk, he⟩ := lt_natCast_iff.mp h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [he]

private theorem sub4_div4_lt {c : PAM M} (hc : 4 ≤ c) : (c - 4) / 4 < c := by
  have h4 : (0 : PAM M) < 4 := by simpa using lt4 (M := M) 0 (by decide)
  have hlt : c - 4 < c := by
    simpa only [add_zero, add_comm (c - 4) 4, add_sub_of_le_pam hc] using
      add_lt_add_left_pam h4 (c - 4)
  have hle : (c - 4) / 4 ≤ 4 * ((c - 4) / 4) :=
    (leA_pam_iff _ _).mp (pa_le_mul_self_left pam_models_PA _ _ ((ltA_pam_iff _ _).mpr h4))
  exact lt_of_le_of_lt (le_trans hle (mul_four_le_of_div4 _)) hlt

private theorem code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

end CGB2Code

theorem fstC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : fstC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (CGB2Code.fstC_le _) (CGB2Code.sub4_div4_lt hc)

theorem sndC_sub4_ltR {c : PAM M} (hc : 4 ≤ c) : sndC (PAM M) ((c - 4) / 4) < c :=
  lt_of_le_of_lt (CGB2Code.sndC_le _) (CGB2Code.sub4_div4_lt hc)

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

namespace CGB2Code

theorem decode_cI (a b : PAM M) :
    4 ≤ cIA (PAM M) a b ∧ (cIA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cIA (PAM M) a b - 4) % 4 = 0 :=
  code_div_mod (by rw [cIA_pam_eqR]; ring) (by simpa using lt4 (M := M) 0 (by decide))

theorem decode_cQ (x a : PAM M) :
    4 ≤ cQA (PAM M) x a ∧ (cQA (PAM M) x a - 4) / 4 = pairC (PAM M) a x ∧
      (cQA (PAM M) x a - 4) % 4 = 1 :=
  code_div_mod (by rw [cQA_pam_eqR]; ring) (by simpa using lt4 (M := M) 1 (by decide))

theorem decode_cM (a b : PAM M) :
    4 ≤ cMA (PAM M) a b ∧ (cMA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cMA (PAM M) a b - 4) % 4 = 2 :=
  code_div_mod (by rw [cMA_pam_eqR]; ring) (by simpa using lt4 (M := M) 2 (by decide))

theorem decode_cE (a b : PAM M) :
    4 ≤ cEA (PAM M) a b ∧ (cEA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cEA (PAM M) a b - 4) % 4 = 3 :=
  code_div_mod (by rw [cEA_pam_eqR]; ring) (by simpa using lt4 (M := M) 3 (by decide))

/-- Recover strict descent for both fields, including a binder or atomic operand. -/
theorem fields_lt {c x y t : PAM M}
    (h : 4 ≤ c ∧ (c - 4) / 4 = pairC (PAM M) x y ∧ (c - 4) % 4 = t) :
    x < c ∧ y < c := by
  simpa only [h.2.1, fstC_pairC, sndC_pairC] using And.intro (fstC_sub4_ltR h.1) (sndC_sub4_ltR h.1)

end CGB2Code

theorem left_lt_cIP (a b : PAM M) : a < cIA (PAM M) a b :=
  (CGB2Code.fields_lt (CGB2Code.decode_cI a b)).1

theorem right_lt_cIP (a b : PAM M) : b < cIA (PAM M) a b :=
  (CGB2Code.fields_lt (CGB2Code.decode_cI a b)).2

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
  rcases CGB2Code.mod4_cases (c - 4) with h0 | h1 | h2 | h3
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

end OpenTuring.ClassicalProof.Arithmetic.Internal
