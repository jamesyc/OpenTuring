/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Syntax
public import Mathlib.Data.Fin.Tuple.Basic

/-! Transport of arithmetic operations, elementary laws, and selected induction families
to a nominal carrier. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic

/-! ## Section 1: Nominal Carrier `PAM M` and Isomorphism with `M` -/

/-- Nominal wrapper around the carrier of an arbitrary arithmetic structure, allowing `CommSemiring`,
`LinearOrder`, `-`, `/`, and `%` instances without creating instance diamonds on `ℕ`. -/
@[ext]
structure PAM (M : Type*) where
  /-- Underlying element of `M`. -/
  raw : M

namespace PAM

section Structure
variable {M : Type*} [PAStructure M]

instance : Zero (PAM M) := ⟨⟨PAStructure.zero⟩⟩
instance : One (PAM M) := ⟨⟨PAStructure.succ PAStructure.zero⟩⟩
instance : Add (PAM M) := ⟨fun a b ↦ ⟨PAStructure.add a.raw b.raw⟩⟩
instance : Mul (PAM M) := ⟨fun a b ↦ ⟨PAStructure.mul a.raw b.raw⟩⟩

/-- Successor operation on `PAM M`. -/
def succ (a : PAM M) : PAM M := ⟨PAStructure.succ a.raw⟩

instance : PAStructure (PAM M) where
  zero := 0
  succ := succ
  add := (· + ·)
  mul := (· * ·)

private theorem evalIn_raw (v : ℕ → PAM M) (t : PATerm) :
    (PATerm.evalIn v t).raw = PATerm.evalIn (fun x ↦ (v x).raw) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

theorem holdsIn_iff_raw (v : ℕ → PAM M) (φ : PAFormula) :
    PAFormula.HoldsIn v φ ↔ PAFormula.HoldsIn (fun x ↦ (v x).raw) φ := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.HoldsIn, PAM.ext_iff, evalIn_raw]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ v) (ih₂ v)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ v) (ih₂ v)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ v) (ih₂ v)
  | all x _ ih =>
    constructor
    · intro h a
      have h' := (ih (Function.update v x ⟨a⟩)).mp (h ⟨a⟩)
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro h a
      refine (ih (Function.update v x a)).mpr ?_
      have h' := h a.raw
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
  | ex x _ ih =>
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.raw, ?_⟩
      have h' := (ih (Function.update v x a)).mp ha
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp h'
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · rintro ⟨a, ha⟩
      refine ⟨⟨a⟩, (ih (Function.update v x ⟨a⟩)).mpr ?_⟩
      refine (holdsIn_congr (fun y _ ↦ ?_)).mp ha
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]

instance : LE (PAM M) := ⟨fun a b ↦ ∃ k : PAM M, a + k = b⟩
instance : LT (PAM M) := ⟨fun a b ↦ a + 1 ≤ b⟩

/-- The witness for this order comparison is the added value itself. -/
theorem le_add_right_pam (a b : PAM M) : a ≤ a + b := ⟨b, rfl⟩

@[simp]
theorem evalIn_var (v : ℕ → PAM M) (x : ℕ) : PATerm.evalIn v (.var x) = v x := rfl

@[simp]
theorem evalIn_add (v : ℕ → PAM M) (t₁ t₂ : PATerm) :
    PATerm.evalIn v (.add t₁ t₂) = PATerm.evalIn v t₁ + PATerm.evalIn v t₂ := rfl

@[simp]
theorem evalIn_zero (v : ℕ → PAM M) : PATerm.evalIn v .zero = 0 := rfl

@[simp]
theorem evalIn_mul (v : ℕ → PAM M) (t₁ t₂ : PATerm) :
    PATerm.evalIn v (.mul t₁ t₂) = PATerm.evalIn v t₁ * PATerm.evalIn v t₂ := rfl

theorem paLe_holdsIn_iff (v : ℕ → PAM M) (a b : PATerm) :
    PAFormula.HoldsIn v (paLe a b) ↔ PATerm.evalIn v a ≤ PATerm.evalIn v b := by
  unfold paLe
  set k := max a.freshVar b.freshVar
  have ha : a.freshVar ≤ k := Nat.le_max_left _ _
  have hb : b.freshVar ≤ k := Nat.le_max_right _ _
  simp only [PAFormula.HoldsIn, evalIn_add, evalIn_var,
    evalIn_update_of_hasVar_false v _ (hasVar_false_of_freshVar_le ha),
    evalIn_update_of_hasVar_false v _ (hasVar_false_of_freshVar_le hb),
    Function.update_self]
  rfl

end Structure

section Laws
variable {M : Type*} [PAStructure M] [ArithmeticLaws M]

instance : ArithmeticLaws (PAM M) where
  succ_ne_zero a h := (inferInstance : ArithmeticLaws M).succ_ne_zero a.raw (congrArg PAM.raw h)
  succ_inj h := PAM.ext ((inferInstance : ArithmeticLaws M).succ_inj (congrArg PAM.raw h))
  add_zero a := PAM.ext ((inferInstance : ArithmeticLaws M).add_zero a.raw)
  add_succ a b := PAM.ext ((inferInstance : ArithmeticLaws M).add_succ a.raw b.raw)
  mul_zero a := PAM.ext ((inferInstance : ArithmeticLaws M).mul_zero a.raw)
  mul_succ a b := PAM.ext ((inferInstance : ArithmeticLaws M).mul_succ a.raw b.raw)

theorem succ_eq_add_one (a : PAM M) : succ a = a + 1 := by
  change PAStructure.succ a = PAStructure.add a (PAStructure.succ PAStructure.zero)
  rw [(inferInstance : ArithmeticLaws (PAM M)).add_succ, (inferInstance : ArithmeticLaws (PAM M)).add_zero]

@[simp]
theorem evalIn_succ (v : ℕ → PAM M) (t : PATerm) :
    PATerm.evalIn v (.succ t) = PATerm.evalIn v t + 1 :=
  succ_eq_add_one (PATerm.evalIn v t)

theorem pam_add_zero (a : PAM M) : a + 0 = a := (inferInstance : ArithmeticLaws (PAM M)).add_zero a
theorem pam_add_succ (a b : PAM M) : a + succ b = succ (a + b) := (inferInstance : ArithmeticLaws (PAM M)).add_succ a b
theorem pam_mul_zero (a : PAM M) : a * 0 = 0 := (inferInstance : ArithmeticLaws (PAM M)).mul_zero a
theorem pam_mul_succ (a b : PAM M) : a * succ b = a * b + a := (inferInstance : ArithmeticLaws (PAM M)).mul_succ a b

/-- Nonzero successors use only the elementary arithmetic laws. -/
theorem add_one_ne_zero (a : PAM M) : a + 1 ≠ 0 := by
  rw [← succ_eq_add_one]
  exact (inferInstance : ArithmeticLaws (PAM M)).succ_ne_zero a

@[simp]
theorem lt_succ_self_pam (a : PAM M) : a < a + 1 :=
  ⟨0, pam_add_zero (a + 1)⟩

theorem paLt_holdsIn_iff (v : ℕ → PAM M) (a b : PATerm) :
    PAFormula.HoldsIn v (paLt a b) ↔ PATerm.evalIn v a < PATerm.evalIn v b := by
  unfold paLt
  rw [paLe_holdsIn_iff, evalIn_succ]
  rfl

theorem pam_le_refl (a : PAM M) : a ≤ a := ⟨0, pam_add_zero a⟩

end Laws

section Induction
variable {M : Type*} [PAStructure M] {admitted : PAFormula → Prop}
variable [FormulaInduction M admitted]

instance : FormulaInduction (PAM M) admitted where
  ind x φ allowed v h0 hs a := by
    let vr : ℕ → M := fun y ↦ (v y).raw
    have upd_eq : ∀ b : M,
        (fun y ↦ (Function.update v x ⟨b⟩ y).raw) = Function.update vr x b := by
      intro b
      funext y
      by_cases hyx : y = x
      · subst hyx; simp [vr]
      · simp [hyx, vr]
    have h0' : PAFormula.HoldsIn (Function.update vr x PAStructure.zero) φ := by
      have h0r := (holdsIn_iff_raw (Function.update v x 0) φ).mp h0
      change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨PAStructure.zero⟩ y).raw) φ at h0r
      rwa [upd_eq PAStructure.zero] at h0r
    have hs' : ∀ b : M, PAFormula.HoldsIn (Function.update vr x b) φ →
        PAFormula.HoldsIn (Function.update vr x (PAStructure.succ b)) φ := by
      intro b hb
      have hb_pam : PAFormula.HoldsIn (Function.update v x ⟨b⟩) φ := by
        rw [holdsIn_iff_raw, upd_eq b]
        exact hb
      have hstep := (holdsIn_iff_raw (Function.update v x (succ ⟨b⟩)) φ).mp (hs ⟨b⟩ hb_pam)
      change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨PAStructure.succ b⟩ y).raw) φ at hstep
      rwa [upd_eq (PAStructure.succ b)] at hstep
    have hres := FormulaInduction.ind (admitted := admitted) x φ allowed vr h0' hs' a.raw
    rw [holdsIn_iff_raw]
    change PAFormula.HoldsIn (fun y ↦ (Function.update v x ⟨a.raw⟩ y).raw) φ
    rwa [upd_eq a.raw]

end Induction

end PAM
end OpenTuring.ClassicalProof.Arithmetic
