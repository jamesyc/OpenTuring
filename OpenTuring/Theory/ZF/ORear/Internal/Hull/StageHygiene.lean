/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-! Substitution laws shared by schematic and ordinary stages. -/

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

namespace ZFStagesP

private theorem listSubst_of_listUsesVar_false {x z : Nat} :
    ∀ xs : List Nat, FOFormulaP.listUsesVar x xs = false → FOFormulaP.listSubst x z xs = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [FOFormulaP.listUsesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.listSubst, ite_eq_right (Ne.symm h.1),
      listSubst_of_listUsesVar_false xs h.2]

private theorem listSubst_listSubst_fresh {x y z : Nat} :
    ∀ xs : List Nat, FOFormulaP.listUsesVar z xs = false →
      FOFormulaP.listSubst z y (FOFormulaP.listSubst x z xs) = FOFormulaP.listSubst x y xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [FOFormulaP.listUsesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.listSubst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    rw [ha, listSubst_listSubst_fresh xs h.2]

theorem subst_of_hasFree_false {x z : Nat} :
    ∀ (φ : FOFormulaP), φ.hasFree x = false → φ.subst x z = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .mem a b, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .pred _ xs _, h => by
    simp only [FOFormulaP.hasFree] at h
    simp only [FOFormulaP.subst, listSubst_of_listUsesVar_false xs h]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.hasFree, Bool.or_eq_false_iff] at h
    simp only [FOFormulaP.subst, subst_of_hasFree_false φ h.1, subst_of_hasFree_false ψ h.2]
  | .all w φ, h => by
    simp only [FOFormulaP.subst]
    if hw : w = x then
      rw [ite_eq_left hw]
    else
      rw [ite_eq_right hw]
      have h' : φ.hasFree x = false := by
        have h2 := h
        simp only [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hw), Bool.not_false,
          Bool.true_and] at h2
        exact h2
      rw [subst_of_hasFree_false φ h']

theorem subst_subst_same {x y z : Nat} {φ : FOFormulaP} (hxy : x ≠ y) :
    (φ.subst x y).subst x z = φ.subst x y :=
  subst_of_hasFree_false _ (FOFormulaP.hasFree_subst_self_false hxy φ)

theorem subst_subst_fresh {x y z : Nat} :
    ∀ (φ : FOFormulaP), φ.usesVar z = false → (φ.subst x z).subst z y = φ.subst x y
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    have hb : (if (if b = x then z else b) = z then y else (if b = x then z else b)) =
        (if b = x then y else b) := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, ite_eq_left hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2), ite_eq_right hbx]
    rw [ha, hb]
  | .mem a b, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [FOFormulaP.subst]
    have ha : (if (if a = x then z else a) = z then y else (if a = x then z else a)) =
        (if a = x then y else a) := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, ite_eq_left hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1), ite_eq_right hax]
    have hb : (if (if b = x then z else b) = z then y else (if b = x then z else b)) =
        (if b = x then y else b) := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, ite_eq_left hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2), ite_eq_right hbx]
    rw [ha, hb]
  | .pred _ xs _, h => by
    simp only [FOFormulaP.usesVar] at h
    simp only [FOFormulaP.subst, listSubst_listSubst_fresh xs h]
  | .imp φ ψ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at h
    simp only [FOFormulaP.subst, subst_subst_fresh φ h.1, subst_subst_fresh ψ h.2]
  | .all w φ, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hwx : w = x then
      simp only [FOFormulaP.subst, ite_eq_left hwx, ite_eq_right (Ne.symm h.1),
        FOFormulaP.subst_noop φ h.2]
    else
      simp only [FOFormulaP.subst, ite_eq_right hwx, ite_eq_right (Ne.symm h.1),
        subst_subst_fresh φ h.2]

end ZFStagesP

end OpenTuring.Theory.ZF.ORear.Internal.Hull
