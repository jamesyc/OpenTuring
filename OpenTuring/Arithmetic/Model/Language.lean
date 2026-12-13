/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import Mathlib.ModelTheory.Syntax

/-! Arithmetic language and term constructors, independent of any arithmetic theory. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Function symbols of first-order Peano arithmetic: `0`, `S`, `+`, `*`. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | succ : ArithFunc 1
  | add : ArithFunc 2
  | mul : ArithFunc 2
  deriving DecidableEq

/-- First-order language of Peano arithmetic `L_arith = {0, S, +, *}` (with built-in `=`). -/
def L_arith : Language.{0, 0} where
  Functions := ArithFunc
  Relations _ := Empty

/-- Bound variable `i : Fin n` as an `L_arith`-term. -/
abbrev bvarA {α : Type*} {n : ℕ} (i : Fin n) : L_arith.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Constant `0` as an `L_arith`-term. -/
abbrev tZero {α : Type*} {n : ℕ} : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.zero Fin.elim0

/-- Successor `S t` as an `L_arith`-term. -/
abbrev tSucc {α : Type*} {n : ℕ} (t : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.succ ![t]

/-- Addition `t₁ + t₂` as an `L_arith`-term. -/
abbrev tAdd {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.add ![t₁, t₂]

/-- Multiplication `t₁ * t₂` as an `L_arith`-term. -/
abbrev tMul {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.mul ![t₁, t₂]

/-- Standard numeral `S^k(0)` as an `L_arith`-term. -/
def numTerm {α : Type*} {n : ℕ} : ℕ → L_arith.Term (α ⊕ Fin n)
  | 0 => tZero
  | k + 1 => tSucc (numTerm k)

/-- Atomic equality formula `t₁ = t₂` in `L_arith`. -/
abbrev eqFA {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.BoundedFormula α n :=
  t₁.bdEqual t₂

end OpenTuring.Arithmetic.Model
