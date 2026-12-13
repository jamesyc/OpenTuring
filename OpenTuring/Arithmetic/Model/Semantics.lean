/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.Language
public import Mathlib.ModelTheory.Semantics

/-! Arithmetic operations and formula semantics in an arbitrary structure. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Standard `L_arith`-structure on `ℕ`. -/
instance instArithNat : L_arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

section ArithOps

variable (A : Type*) [L_arith.Structure A]

def zeroA : A := Structure.funMap (L := L_arith) ArithFunc.zero Fin.elim0
def succA (x : A) : A := Structure.funMap (L := L_arith) ArithFunc.succ ![x]
def addA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.add ![x, y]
def mulA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.mul ![x, y]

def ofNatA : ℕ → A
  | 0 => zeroA A
  | k + 1 => succA A (ofNatA k)

def leA (x y : A) : Prop := ∃ z : A, addA A x z = y
def ltA (x y : A) : Prop := ∃ z : A, addA A x (succA A z) = y

end ArithOps

@[simp] theorem realize_tZero {A : Type*} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (v : α → A) (xs : Fin n → A) :
    (tZero (α := α) (n := n)).realize (Sum.elim v xs) = zeroA A := by
  simp only [zeroA, Term.realize]
  congr 1; funext i; exact Fin.elim0 i

@[simp] theorem realize_tSucc {A : Type*} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tSucc t).realize (Sum.elim v xs) = succA A (t.realize (Sum.elim v xs)) := by
  simp only [succA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl

@[simp] theorem realize_tAdd {A : Type*} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tAdd t₁ t₂).realize (Sum.elim v xs) =
      addA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [addA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_tMul {A : Type*} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tMul t₁ t₂).realize (Sum.elim v xs) =
      mulA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [mulA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_numTerm {A : Type*} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (k : ℕ) (v : α → A) (xs : Fin n → A) :
    (numTerm (α := α) (n := n) k).realize (Sum.elim v xs) = ofNatA A k := by
  induction k with
  | zero => simp [numTerm, ofNatA]
  | succ k ih => simp [numTerm, ofNatA, ih]

end OpenTuring.Arithmetic.Model
