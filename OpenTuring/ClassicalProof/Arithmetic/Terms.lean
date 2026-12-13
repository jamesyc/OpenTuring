/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

/-! Finite first-order arithmetic syntax, capture-aware substitution, and the formula for
Cantor pairing. -/

@[expose] public section

namespace OpenTuring.ClassicalProof

/-- First-order terms in the language of Peano Arithmetic
$\mathcal{L}_{\mathrm{PA}} = \{0, S, +, \times\}$. -/
inductive PATerm : Type where
  | var (x : Nat) : PATerm
  | zero : PATerm
  | succ (t : PATerm) : PATerm
  | add (t₁ t₂ : PATerm) : PATerm
  | mul (t₁ t₂ : PATerm) : PATerm
  deriving DecidableEq, Repr

/-- Standard numeral $\overline{n}$ in $\mathcal{L}_{\mathrm{PA}}$. -/
def PATerm.ofNat : Nat → PATerm
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

/-- Whether variable `x` occurs in a `PATerm`. -/
def PATerm.hasVar (x : Nat) : PATerm → Bool
  | .var y => y == x
  | .zero => false
  | .succ t => t.hasVar x
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.hasVar x || t₂.hasVar x

/-- Smallest variable index strictly greater than every variable occurring in a `PATerm`. -/
def PATerm.freshVar : PATerm → Nat
  | .var x => x + 1
  | .zero => 0
  | .succ t => t.freshVar
  | .add t₁ t₂ | .mul t₁ t₂ => max t₁.freshVar t₂.freshVar

/-- Substitute term `s` for variable `x` in a `PATerm`. -/
def PATerm.subst : PATerm → Nat → PATerm → PATerm
  | .var y, x, s => if y == x then s else .var y
  | .zero, _, _ => .zero
  | .succ t, x, s => .succ (t.subst x s)
  | .add t₁ t₂, x, s => .add (t₁.subst x s) (t₂.subst x s)
  | .mul t₁ t₂, x, s => .mul (t₁.subst x s) (t₂.subst x s)

/-- First-order formulas of Peano Arithmetic with variables indexed by `Nat`. -/
inductive PAFormula : Type where
  | bot : PAFormula
  | eq (t₁ t₂ : PATerm) : PAFormula
  | and (φ ψ : PAFormula) : PAFormula
  | or (φ ψ : PAFormula) : PAFormula
  | imp (φ ψ : PAFormula) : PAFormula
  | all (x : Nat) (φ : PAFormula) : PAFormula
  | ex (x : Nat) (φ : PAFormula) : PAFormula
  deriving DecidableEq, Repr

/-- Rename every variable in an arithmetic term. -/
def PATerm.rename (σ : Nat → Nat) : PATerm → PATerm
  | .var x => .var (σ x)
  | .zero => .zero
  | .succ t => .succ (PATerm.rename σ t)
  | .add t₁ t₂ => .add (PATerm.rename σ t₁) (PATerm.rename σ t₂)
  | .mul t₁ t₂ => .mul (PATerm.rename σ t₁) (PATerm.rename σ t₂)

/-- Rename both free variables and binders. Injectivity guarantees capture preservation. -/
def PAFormula.rename (σ : Nat → Nat) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (PATerm.rename σ t₁) (PATerm.rename σ t₂)
  | .and φ ψ => .and (PAFormula.rename σ φ) (PAFormula.rename σ ψ)
  | .or φ ψ => .or (PAFormula.rename σ φ) (PAFormula.rename σ ψ)
  | .imp φ ψ => .imp (PAFormula.rename σ φ) (PAFormula.rename σ ψ)
  | .all x φ => .all (σ x) (PAFormula.rename σ φ)
  | .ex x φ => .ex (σ x) (PAFormula.rename σ φ)

/-- Negation $\neg \varphi := \varphi \to \bot$. -/
abbrev PAFormula.not (φ : PAFormula) : PAFormula := .imp φ .bot

/-- Non-strict inequality $a \le b := \exists k,\, a + k = b$ with a fresh witness variable `k`. -/
def paLe (a b : PATerm) : PAFormula :=
  let k := max a.freshVar b.freshVar
  .ex k (.eq (.add a (.var k)) b)

/-- Strict inequality $a < b := S(a) \le b$. -/
def paLt (a b : PATerm) : PAFormula :=
  paLe (.succ a) b

/-- Whether variable `x` occurs free in a `PAFormula`. -/
def PAFormula.hasFree (x : Nat) : PAFormula → Bool
  | .bot => false
  | .eq t₁ t₂ => t₁.hasVar x || t₂.hasVar x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasFree x || ψ.hasFree x
  | .all y φ | .ex y φ => !(y == x) && φ.hasFree x

/-- Whether term `s` is free for `x` in `φ` (no free occurrence of `x` lies under a binder
for any variable occurring in `s`). -/
def PAFormula.freeFor (x : Nat) (s : PATerm) : PAFormula → Bool
  | .bot | .eq _ _ => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.freeFor x s && ψ.freeFor x s
  | .all y φ | .ex y φ => (y == x) || ((!φ.hasFree x || !s.hasVar y) && φ.freeFor x s)

/-- Substitute term `s` for free occurrences of variable `x` in `φ`. -/
def PAFormula.subst (x : Nat) (s : PATerm) : PAFormula → PAFormula
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst x s) (t₂.subst x s)
  | .and φ ψ => .and (φ.subst x s) (ψ.subst x s)
  | .or φ ψ => .or (φ.subst x s) (ψ.subst x s)
  | .imp φ ψ => .imp (φ.subst x s) (ψ.subst x s)
  | .all y φ => if y == x then .all y φ else .all y (φ.subst x s)
  | .ex y φ => if y == x then .ex y φ else .ex y (φ.subst x s)

/-! ### Arithmetization of pairing -/

/-- Polynomial characterization $2 z = 2 x + (x + y)(x + y + 1)$ of `z = cantorPair x y`. -/
def paCantorPairEq (x y z : PATerm) : PAFormula :=
  let s := PATerm.add x y
  .eq (.mul (.ofNat 2) z) (.add (.mul (.ofNat 2) x) (.mul s (.succ s)))

end OpenTuring.ClassicalProof
