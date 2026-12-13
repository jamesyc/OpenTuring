/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.Language

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Weaken free-variable indices of an `L_arith`-term from `Fin m` to `Fin n` (`m ≤ n`). -/
def liftT {m n : ℕ} (h : m ≤ n) (t : L_arith.Term (Empty ⊕ Fin m)) :
    L_arith.Term (Empty ⊕ Fin n) :=
  t.relabel (Sum.map id (Fin.castLE h))

/-- Syntactic `<` formula `t₁ < t₂` (`∃ d, t₁ + S d = t₂`). -/
def fLt {n : ℕ} (t₁ t₂ : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  BoundedFormula.ex
    (eqFA (tAdd (liftT (Nat.le_succ n) t₁) (tSucc (bvarA ⟨n, Nat.lt_succ_self n⟩)))
      (liftT (Nat.le_succ n) t₂))

/-- Syntactic Cantor-pairing graph `cPair x y = z`. -/
def fCPair {n : ℕ} (x y z : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  let x' := liftT (Nat.le_add_right n 2) x
  let y' := liftT (Nat.le_add_right n 2) y
  let z' := liftT (Nat.le_add_right n 2) z
  let s : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let tr : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    eqFA s (tAdd x' y') ⊓
    eqFA (tMul (numTerm 2) tr) (tMul s (tSucc s)) ⊓
    eqFA z' (tAdd tr x')))

/-- Syntactic Gödel-`β` graph `betaA a b i = y`. -/
def fBeta {n : ℕ} (a b i y : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  let a' := liftT (Nat.le_add_right n 2) a
  let b' := liftT (Nat.le_add_right n 2) b
  let i' := liftT (Nat.le_add_right n 2) i
  let y' := liftT (Nat.le_add_right n 2) y
  let m' := tSucc (tMul (tSucc i') b')
  let q : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let d : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    eqFA a' (tAdd (tMul m' q) y') ⊓ eqFA (tAdd y' (tSucc d)) m'))

/-- Syntactic disjunction over a finite list of `L_arith` formulas. -/
def fDisj {n : ℕ} : List (L_arith.BoundedFormula Empty n) → L_arith.BoundedFormula Empty n
  | [] => ⊥
  | φ :: φs => φ ⊔ fDisj φs

end OpenTuring.Arithmetic.Model
