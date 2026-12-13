/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Transport
public import OpenTuring.Arithmetic.Model.Semantics

/-! Ordinary arithmetic syntax translation on an arbitrary arithmetic structure.
No induction or sequence-coding assumption is required for evaluation. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Translation

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic

instance instLArithPAM (M : Type*) [PAStructure M] : L_arith.Structure (PAM M) where
  funMap
    | .zero, _ => 0
    | .succ, v => PAM.succ (v 0)
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

/-- Translate an `L_arith.Term (Empty ⊕ Fin n)` into a `PATerm` using variables `0 .. n-1`. -/
def termToPA {n : ℕ} : L_arith.Term (Empty ⊕ Fin n) → PATerm
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i.val
  | .func .zero _ => .zero
  | .func .succ v => .succ (termToPA (v 0))
  | .func .add v => .add (termToPA (v 0)) (termToPA (v 1))
  | .func .mul v => .mul (termToPA (v 0)) (termToPA (v 1))

/-- Translate an `L_arith.BoundedFormula Empty n` into a `PAFormula` using variables `0 .. n-1`. -/
def bfToPA : {n : ℕ} → L_arith.BoundedFormula Empty n → PAFormula
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .eq (termToPA t₁) (termToPA t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => .imp (bfToPA φ) (bfToPA ψ)
  | n, .all φ => .all n (bfToPA φ)

variable {M : Type*} [PAStructure M]

@[simp] theorem zeroA_pam : zeroA (PAM M) = (0 : PAM M) := rfl
@[simp] theorem succA_pam [ArithmeticLaws M] (x : PAM M) :
    succA (PAM M) x = x + 1 := PAM.succ_eq_add_one x
@[simp] theorem addA_pam (x y : PAM M) : addA (PAM M) x y = x + y := rfl
@[simp] theorem mulA_pam (x y : PAM M) : mulA (PAM M) x y = x * y := rfl

theorem evalIn_termToPA {n : ℕ} :
    ∀ (t : L_arith.Term (Empty ⊕ Fin n)) (v : ℕ → PAM M) (xs : Fin n → PAM M),
      (∀ i : Fin n, v i.val = xs i) →
      PATerm.evalIn v (termToPA t) = t.realize (Sum.elim default xs)
  | .var (.inl e), _, _, _ => Empty.elim e
  | .var (.inr i), v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize_var, Sum.elim_inr]
    exact h i
  | .func .zero _, _, _, _ => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    rfl
  | .func .succ ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih := evalIn_termToPA (ts 0) v xs h
    change PAM.succ (PATerm.evalIn v (termToPA (ts 0))) =
      PAM.succ ((ts 0).realize (Sum.elim default xs))
    rw [ih]
  | .func .add ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih0 := evalIn_termToPA (ts 0) v xs h
    have ih1 := evalIn_termToPA (ts 1) v xs h
    change PATerm.evalIn v (termToPA (ts 0)) + PATerm.evalIn v (termToPA (ts 1)) =
      (ts 0).realize (Sum.elim default xs) + (ts 1).realize (Sum.elim default xs)
    rw [ih0, ih1]
  | .func .mul ts, v, xs, h => by
    simp only [termToPA, PATerm.evalIn, Term.realize]
    have ih0 := evalIn_termToPA (ts 0) v xs h
    have ih1 := evalIn_termToPA (ts 1) v xs h
    change PATerm.evalIn v (termToPA (ts 0)) * PATerm.evalIn v (termToPA (ts 1)) =
      (ts 0).realize (Sum.elim default xs) * (ts 1).realize (Sum.elim default xs)
    rw [ih0, ih1]

theorem holdsIn_bfToPA :
    ∀ {n : ℕ} (φ : L_arith.BoundedFormula Empty n) (v : ℕ → PAM M) (xs : Fin n → PAM M),
      (∀ i : Fin n, v i.val = xs i) →
      (PAFormula.HoldsIn v (bfToPA φ) ↔ φ.Realize default xs)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.Realize]
    rw [evalIn_termToPA t₁ v xs h, evalIn_termToPA t₂ v xs h]
  | _, .rel r _, _, _, _ => Empty.elim r
  | _, .imp φ ψ, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.realize_imp]
    exact imp_congr (holdsIn_bfToPA φ v xs h) (holdsIn_bfToPA ψ v xs h)
  | n, .all φ, v, xs, h => by
    simp only [bfToPA, PAFormula.HoldsIn, BoundedFormula.realize_all]
    refine forall_congr' fun a => holdsIn_bfToPA φ (Function.update v n a) (Fin.snoc xs a) fun i =>
      ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.update_of_ne (Nat.ne_of_lt j.isLt)]
      exact h j

end OpenTuring.ClassicalProof.Arithmetic.Translation
