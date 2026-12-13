/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.PA.Coding

/-! The standard model of the arithmetic language and its numeric operations. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

@[simp] theorem zeroA_nat : zeroA ℕ = 0 := rfl
@[simp] theorem succA_nat (x : ℕ) : succA ℕ x = x + 1 := rfl
@[simp] theorem addA_nat (x y : ℕ) : addA ℕ x y = x + y := rfl
@[simp] theorem mulA_nat (x y : ℕ) : mulA ℕ x y = x * y := rfl
@[simp] theorem ofNatA_nat (k : ℕ) : ofNatA ℕ k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ofNatA, ih]

@[simp] theorem leA_nat (x y : ℕ) : leA ℕ x y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, hz⟩; simp at hz; omega
  · intro h; exact ⟨y - x, by simp; omega⟩

@[simp] theorem ltA_nat (x y : ℕ) : ltA ℕ x y ↔ x < y := by
  constructor
  · rintro ⟨z, hz⟩; simp at hz; omega
  · intro h; exact ⟨y - x - 1, by simp; omega⟩

theorem nat_models_PA : ℕ ⊨ PA := by
  apply model_of_capabilities
  · exact ⟨Nat.succ_ne_zero, Nat.succ.inj, Nat.add_zero, Nat.add_succ, Nat.mul_zero, Nat.mul_succ⟩
  · intro n formula _ parameters base step number
    induction number with
    | zero => exact base
    | succ n ih => exact step n ih

theorem divA_nat (a b : ℕ) : divA ℕ a b = a / b := by
  refine (pa_divMod_of_spec nat_models_PA (q := a / b) (r := a % b) ?_).1
  by_cases hb : b = 0
  · subst hb; left; simp [zeroA_nat]
  · right; refine ⟨hb, ?_, ?_⟩
    · simp only [addA_nat, mulA_nat]; exact (Nat.div_add_mod a b).symm
    · simp only [ltA_nat]; exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

theorem modA_nat (a b : ℕ) : modA ℕ a b = a % b := by
  refine (pa_divMod_of_spec nat_models_PA (q := a / b) (r := a % b) ?_).2
  by_cases hb : b = 0
  · subst hb; left; simp [zeroA_nat]
  · right; refine ⟨hb, ?_, ?_⟩
    · simp only [addA_nat, mulA_nat]; exact (Nat.div_add_mod a b).symm
    · simp only [ltA_nat]; exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

theorem subA_nat (a b : ℕ) : subA ℕ a b = a - b := by
  by_cases h : b ≤ a
  · exact pa_sub_eq_of_add_eq nat_models_PA (show addA ℕ b (a - b) = a from Nat.add_sub_of_le h)
  · have hno : ¬ ∃ d : ℕ, addA ℕ b d = a := fun ⟨d, hd⟩ => by
      rw [addA_nat] at hd; omega
    rw [subA, dite_eq_right hno, zeroA_nat]; omega


end OpenTuring.Arithmetic.Model
