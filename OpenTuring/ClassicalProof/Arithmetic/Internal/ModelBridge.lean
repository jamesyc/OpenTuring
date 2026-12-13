/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Models
public import OpenTuring.ClassicalProof.Arithmetic.ModelTheory
public import OpenTuring.Arithmetic.Model.PA.Coding

/-! Read the nominal arithmetic carrier as a first-order PA model with the same arithmetic
operations and sequence coding. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Translation

/-! ## PA model assembly -/

section ModelBridge

variable {M : Type*} [PAStructure M] [PAModel M]

@[simp] theorem ofNatA_pam (n : ℕ) : ofNatA (PAM M) n = (n : PAM M) := by
  induction n with
  | zero => simp [ofNatA]
  | succ k ih =>
    simp only [ofNatA, succA_pam, ih, Nat.cast_succ]

/-- Full PA is the specialization admitting every translated induction formula. -/
theorem pam_models_PA : PAM M ⊨ OpenTuring.Arithmetic.Model.PA :=
  models_withInduction_pam (admitted := fun _ => True) (fun _ _ => True) (fun _ _ _ => trivial)

/-! ## 2. Exact Dictionary Between `PAM M` and `OpenTuring.Arithmetic.Model` Arithmetic -/

omit [PAModel M] in
theorem leA_pam_iff (x y : PAM M) : leA (PAM M) x y ↔ x ≤ y := Iff.rfl

theorem ltA_pam_iff (x y : PAM M) : ltA (PAM M) x y ↔ x < y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam] at hz
    rw [← hz]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam]
    rw [← hz]
    ring

private theorem div_zero_pam' (a : PAM M) : a / 0 = 0 := dite_eq_right (lt_irrefl _)

private theorem mod_zero_pam' (a : PAM M) : a % 0 = a := dite_eq_right (lt_irrefl _)

private theorem divModA_pam (a b : PAM M) :
    divA (PAM M) a b = a / b ∧ modA (PAM M) a b = a % b := by
  have hPA := pam_models_PA (M := M)
  by_cases hb : b = 0
  · subst hb
    exact ⟨(pa_div_zero hPA a).trans (div_zero_pam' a).symm,
      (pa_mod_zero hPA a).trans (mod_zero_pam' a).symm⟩
  · have hpos : 0 < b := lt_of_le_of_ne (zero_le_pam b) (Ne.symm hb)
    exact pa_div_eq_of_eq_mul_add hPA hb (div_add_mod_pam a b).symm
      ((ltA_pam_iff _ _).mpr (mod_lt_pam a hpos))

theorem divA_pam_eq (a b : PAM M) : divA (PAM M) a b = a / b := (divModA_pam a b).1

theorem modA_pam_eq (a b : PAM M) : modA (PAM M) a b = a % b := (divModA_pam a b).2

theorem betaA_pam_eq (c d i : PAM M) : betaA (PAM M) c d i = mBeta c d i := by
  unfold betaA mBeta
  rw [modA_pam_eq]
  simp only [succA_pam, mulA_pam]
  congr 1
  ring

/-- `cPairA` in `OpenTuring.Arithmetic.Model` is **IDENTICAL** to `mPair` in the nominal. -/
theorem cPairA_pam_eq (x y : PAM M) : cPairA (PAM M) x y = mPair x y := by
  unfold cPairA triA mPair
  rw [divA_pam_eq]
  simp only [addA_pam, mulA_pam, succA_pam, ofNatA_pam, Nat.cast_ofNat]
  exact add_comm _ _

/-- `pairC x y = cPairA y x = mPair y x`. -/
theorem pairC_pam_eq (x y : PAM M) : pairC (PAM M) x y = mPair y x :=
  cPairA_pam_eq y x

end ModelBridge

end OpenTuring.ClassicalProof.Arithmetic.Internal
