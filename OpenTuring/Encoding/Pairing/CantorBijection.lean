/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.Encoding.Pairing.Model
public import Foundation.FirstOrder.Arithmetic.Induction.Basic
public import Mathlib.Tactic.NormNum

/-! Arithmetic laws of the second-coordinate Cantor pairing in models of IΣ₁. -/
@[expose] public section
namespace OpenTuring.Internal

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem cantor_eq (a b : V) :
    2 * cantor a b = (a + b) * ((a + b) + 1) + 2 * b :=
  two_mul_cantor a b

theorem eq_cantor_iff (z a b : V) :
    z = cantor a b ↔ 2 * z = (a + b) * ((a + b) + 1) + 2 * b :=
  cantor_eq_iff

@[definability] instance cantor_definable : 𝚺ᴬ₀-Function₂[V] (cantor : V → V → V) :=
  cantor_defined.to_definable

@[simp] theorem cantor_zero : cantor (0 : V) 0 = 0 := by
  symm
  exact (eq_cantor_iff _ _ _).mpr (by simp)

theorem cantor_next (a b : V) : cantor a (b + 1) = cantor (a + 1) b + 1 := by
  symm
  apply (eq_cantor_iff _ _ _).mpr
  rw [mul_add, cantor_eq]
  simp only [mul_add, add_mul, mul_one, one_mul]
  ac_rfl

theorem cantor_wrap (b : V) : cantor (b + 1) 0 = cantor 0 b + 1 := by
  symm
  apply (eq_cantor_iff _ _ _).mpr
  rw [mul_add, cantor_eq]
  simp only [zero_add, add_zero, mul_zero, mul_one, one_mul,
    ← one_add_one_eq_two, mul_add, add_mul]
  ac_rfl

theorem cantor_factor (a b : V) : cantor a b = cantor (a + b) 0 + b := by
  symm
  apply (eq_cantor_iff _ a b).mpr
  rw [mul_add, cantor_eq]
  simp only [add_zero, mul_zero]

theorem cantor_descend {a b n : V} (sum : a + b = n + 1) :
    cantor a b = b + 1 + cantor 0 n := by
  rw [cantor_factor, sum, cantor_wrap]
  ac_rfl

theorem cantor_surjective (n : V) : ∃ a b, cantor a b = n := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact ⟨0, 0, cantor_zero⟩
  | succ n ih =>
    obtain ⟨a, b, eq⟩ := ih
    by_cases zero : a = 0
    · subst a
      exact ⟨b + 1, 0, by rw [cantor_wrap, eq]⟩
    · obtain ⟨k, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
      exact ⟨k, b + 1, by rw [cantor_next, eq]⟩
  | hP => definability

private theorem triangular_next (s : V) : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * s + 2 := by
  simp only [← one_add_one_eq_two, mul_add, add_mul, mul_one, one_mul]
  ac_rfl

theorem cantor_diagonal_lt (a b c d : V) (h : a + b < c + d) : cantor a b < cantor c d := by
  have hb : b ≤ a + b := by simp
  have hs : a + b + 1 ≤ c + d := succ_le_iff_lt.mpr h
  have hp : (a + b + 1) * (a + b + 1 + 1) ≤ (c + d) * (c + d + 1) :=
    mul_le_mul hs (_root_.add_le_add hs (_root_.le_refl 1)) (by simp) (by simp)
  have before : 2 * cantor a b < 2 * cantor c d := calc
    2 * cantor a b = (a + b) * (a + b + 1) + 2 * b := cantor_eq a b
    _ ≤ (a + b) * (a + b + 1) + 2 * (a + b) :=
      _root_.add_le_add (_root_.le_refl _) (mul_le_mul_of_nonneg_left hb (by simp))
    _ < (a + b) * (a + b + 1) + 2 * (a + b) + 2 := by simp
    _ = (a + b + 1) * (a + b + 1 + 1) := (triangular_next _).symm
    _ ≤ (c + d) * (c + d + 1) := hp
    _ ≤ (c + d) * (c + d + 1) + 2 * d := by simp
    _ = 2 * cantor c d := (cantor_eq c d).symm
  by_contra wrong
  exact (_root_.not_lt_of_ge (mul_le_mul_of_nonneg_left (_root_.not_lt.mp wrong) (by simp))) before

theorem cantor_injective {a b c d : V} (eq : cantor a b = cantor c d) : a = c ∧ b = d := by
  have diagonal : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with less | same | greater
    · exact False.elim (_root_.ne_of_lt (cantor_diagonal_lt _ _ _ _ less) eq)
    · exact same
    · exact False.elim (_root_.ne_of_lt (cantor_diagonal_lt _ _ _ _ greater) eq.symm)
  have areEqual := congrArg (fun n : V => 2 * n) eq
  rw [cantor_eq, cantor_eq, diagonal] at areEqual
  have right : b = d := mul_left_cancel₀ (by simp : (2 : V) ≠ 0) (add_left_cancel areEqual)
  subst d
  exact ⟨add_right_cancel diagonal, rfl⟩

end OpenTuring.Internal
