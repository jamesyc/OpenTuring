/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Calculus.ORear.Codes
public import Mathlib.Data.Nat.Notation

/-! Frozen historical declarations used by the standalone Challenge. -/
@[expose] public section
namespace ConjectureMachines

/-- The Cantor pairing function $\operatorname{cantorPair}(x, y) = x + \frac{(x+y)(x+y+1)}{2}$
computed by `builtin_pair` in `zf2.nql`. -/
def cantorPair (x y : ℕ) : ℕ :=
  x + (x + y) * (x + y + 1) / 2

/-- Gödel number of the atomic equality formula $v_x = v_y$ (`weq` in `zf2.nql`). -/
def zfEq (x y : ℕ) : ℕ :=
  cantorPair (cantorPair x y) 0

/-- Gödel number of the atomic membership formula $v_x \in v_y$ (`wel` in `zf2.nql`). -/
def zfMem (x y : ℕ) : ℕ :=
  cantorPair (cantorPair x y) 1

/-- Gödel number of the implication formula $\varphi \to \psi$ (`wim` in `zf2.nql`). -/
def zfImp (φ ψ : ℕ) : ℕ :=
  cantorPair (cantorPair φ ψ) 2

/-- Gödel number of the negation formula $\neg \varphi$ (`wn` in `zf2.nql`). -/
def zfNot (φ : ℕ) : ℕ :=
  cantorPair φ 3

/-- Gödel number of the universal formula $\forall v_x\, \varphi$ (`wal` in `zf2.nql`). -/
def zfAll (x φ : ℕ) : ℕ :=
  cantorPair (cantorPair x φ) 4

/-- Gödel number of the existential abbreviation
$\exists v_x\, \varphi \equiv \neg \forall v_x \neg \varphi$ (`wex` in `zf2.nql`). -/
def zfEx (x φ : ℕ) : ℕ :=
  zfNot (zfAll x (zfNot φ))

/-- Gödel number of the conjunction abbreviation
$\varphi \land \psi \equiv \neg (\varphi \to \neg \psi)$ (`wa` in `zf2.nql`). -/
def zfAnd (φ ψ : ℕ) : ℕ :=
  zfNot (zfImp φ (zfNot ψ))

/-- Axiom scheme `B1`: $(\varphi \to \psi) \to ((\psi \to \chi) \to (\varphi \to \chi))$. -/
def axB1 (φ ψ χ : ℕ) : ℕ :=
  zfImp (zfImp φ ψ) (zfImp (zfImp ψ χ) (zfImp φ χ))

/-- Axiom scheme `B2`: $(\neg \varphi \to \varphi) \to \varphi$. -/
def axB2 (φ : ℕ) : ℕ :=
  zfImp (zfImp (zfNot φ) φ) φ

/-- Axiom scheme `B3`: $\varphi \to (\neg \varphi \to \psi)$. -/
def axB3 (φ ψ : ℕ) : ℕ :=
  zfImp φ (zfImp (zfNot φ) ψ)

/-- Axiom scheme `B4`:
$\forall v_x (\varphi \to \psi) \to (\forall v_x \varphi \to \forall v_x \psi)$. -/
def axB4 (x φ ψ : ℕ) : ℕ :=
  zfImp (zfAll x (zfImp φ ψ)) (zfImp (zfAll x φ) (zfAll x ψ))

/-- Axiom scheme `B6a`:
$(v_x = v_y \to \forall v_z\, v_x = v_y) \land (v_x \in v_y \to \forall v_z\, v_x \in v_y)$. -/
def axB6a (x y z : ℕ) : ℕ :=
  zfAnd (zfImp (zfEq x y) (zfAll z (zfEq x y))) (zfImp (zfMem x y) (zfAll z (zfMem x y)))

/-- Axiom scheme `B6b`:
$\forall v_x \forall v_y \varphi \to \forall v_y \forall v_x \varphi$. -/
def axB6b (x y φ : ℕ) : ℕ :=
  zfImp (zfAll x (zfAll y φ)) (zfAll y (zfAll x φ))

/-- Axiom scheme `B6c`: $\exists v_x \forall v_x \varphi \to \varphi$. -/
def axB6c (x φ : ℕ) : ℕ :=
  zfImp (zfEx x (zfAll x φ)) φ

/-- Axiom scheme `B7`: $\exists v_x\, v_x = v_y$. -/
def axB7 (x y : ℕ) : ℕ :=
  zfEx x (zfEq x y)

/-- Axiom scheme `B8a`: $v_x = v_y \to (v_x = v_z \to v_y = v_z)$. -/
def axB8a (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfEq x z) (zfEq y z))

/-- Axiom scheme `B8b`: $v_x = v_y \to (v_x \in v_z \to v_y \in v_z)$. -/
def axB8b (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfMem x z) (zfMem y z))

/-- Axiom scheme `B8c`: $v_x = v_y \to (v_z \in v_x \to v_z \in v_y)$. -/
def axB8c (x y z : ℕ) : ℕ :=
  zfImp (zfEq x y) (zfImp (zfMem z x) (zfMem z y))

/-- Axiom of Extensionality (`EXT`):
$\forall v_2 ((v_2 \in v_0 \to v_2 \in v_1) \land (v_2 \in v_1 \to v_2 \in v_0)) \to v_0 = v_1$. -/
def axExt : ℕ :=
  zfImp
    (zfAll 2 (zfAnd (zfImp (zfMem 2 0) (zfMem 2 1)) (zfImp (zfMem 2 1) (zfMem 2 0))))
    (zfEq 0 1)

/-- Helper formula $\exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi)$ used in `axRep`. -/
def axRepRhs (φ : ℕ) : ℕ :=
  zfEx 3 (zfAnd (zfMem 3 0) (zfAll 1 φ))

/-- Axiom scheme of Replacement (`REP`):
$\forall v_3 \exists v_1 \forall v_2 (\forall v_1 \varphi \to v_2 = v_1) \to
  \exists v_1 \forall v_2 ((v_2 \in v_1 \to \exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi))
    \land (\exists v_3 (v_3 \in v_0 \land \forall v_1 \varphi) \to v_2 \in v_1))$. -/
def axRep (φ : ℕ) : ℕ :=
  zfImp
    (zfAll 3 (zfEx 1 (zfAll 2 (zfImp (zfAll 1 φ) (zfEq 2 1)))))
    (zfEx 1 (zfAll 2
      (zfAnd (zfImp (zfMem 2 1) (axRepRhs φ)) (zfImp (axRepRhs φ) (zfMem 2 1)))))

/-- Axiom of Power Set (`POW`):
$\exists v_1 \forall v_2 (\forall v_3 (v_3 \in v_2 \to v_3 \in v_0) \to v_2 \in v_1)$. -/
def axPow : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfAll 3 (zfImp (zfMem 3 2) (zfMem 3 0))) (zfMem 2 1)))

/-- Axiom of Union (`UNI`):
$\exists v_1 \forall v_2 (\exists v_3 (v_2 \in v_3 \land v_3 \in v_0) \to v_2 \in v_1)$. -/
def axUni : ℕ :=
  zfEx 1 (zfAll 2 (zfImp (zfEx 3 (zfAnd (zfMem 2 3) (zfMem 3 0))) (zfMem 2 1)))

/-- Helper singleton-characterization formula
$\forall v_1 ((v_1 \in v_2 \to v_1 = v_0) \land (v_1 = v_0 \to v_1 \in v_2))$ used in `axInf`. -/
def axInfSingleton : ℕ :=
  zfAll 1 (zfAnd (zfImp (zfMem 1 2) (zfEq 1 0)) (zfImp (zfEq 1 0) (zfMem 1 2)))

/-- Axiom of Infinity (`INF`):
$\exists v_1 (v_0 \in v_1 \land \forall v_0 (v_0 \in v_1 \to
  \exists v_2 (v_2 \in v_1 \land \forall v_1 (v_1 \in v_2 \leftrightarrow v_1 = v_0))))$. -/
def axInf : ℕ :=
  zfEx 1
    (zfAnd (zfMem 0 1)
      (zfAll 0 (zfImp (zfMem 0 1) (zfEx 2 (zfAnd (zfMem 2 1) axInfSingleton)))))

/-! ### 3a. O'Rear's `zf2.nql` Hilbert System (`ZFProvable`, `ZFInconsistent`) -/

/-- The inductive provability predicate `ZFProvable φ` of Stefan O'Rear's `zf2.nql` (and Andrew
Wade's post-`10fcf152b3` `zf2.py`) Hilbert system for Zermelo–Fraenkel set theory, combining
Tarski's substitution-free first-order system $S_2$ (`B1..B8c`, `mp`, `gen`) with the ZF axioms
(`ext`, `rep`, `pow`, `uni`, `inf`). Proved sound in Mathlib's `ZFSet.{0}` in
`Cryptids.Semantics.Zf.Soundness`. -/
inductive ZFProvable : ℕ → Prop where
  | moot : ZFProvable (zfEq 0 0)
  | mp {φ ψ : ℕ} : ZFProvable φ → ZFProvable (zfImp φ ψ) → ZFProvable ψ
  | gen (x : ℕ) {φ : ℕ} : ZFProvable φ → ZFProvable (zfAll x φ)
  | b1 (φ ψ χ : ℕ) : ZFProvable (axB1 φ ψ χ)
  | b2 (φ : ℕ) : ZFProvable (axB2 φ)
  | b3 (φ ψ : ℕ) : ZFProvable (axB3 φ ψ)
  | b4 (x φ ψ : ℕ) : ZFProvable (axB4 x φ ψ)
  | b6a (x y z : ℕ) (hxz : x ≠ z) (hzy : z ≠ y) : ZFProvable (axB6a x y z)
  | b6b (x y φ : ℕ) : ZFProvable (axB6b x y φ)
  | b6c (x φ : ℕ) : ZFProvable (axB6c x φ)
  | b7 (x y : ℕ) : ZFProvable (axB7 x y)
  | b8a (x y z : ℕ) : ZFProvable (axB8a x y z)
  | b8b (x y z : ℕ) : ZFProvable (axB8b x y z)
  | b8c (x y z : ℕ) : ZFProvable (axB8c x y z)
  | ext : ZFProvable axExt
  | rep (φ : ℕ) : ZFProvable (axRep φ)
  | pow : ZFProvable axPow
  | uni : ZFProvable axUni
  | inf : ZFProvable axInf

/-- Inconsistency of O'Rear's `ZFProvable` Hilbert system: the contradiction formula
$v_0 \in v_0$ (`zfMem 0 0 = 1`) is provable. -/
def ZFInconsistent : Prop :=
  ZFProvable (zfMem 0 0)


end ConjectureMachines

namespace ZF171

private theorem same_cantorPair : OpenTuring.Calculus.ORear.cantorPair = ConjectureMachines.cantorPair := by
  unfold OpenTuring.Calculus.ORear.cantorPair ConjectureMachines.cantorPair
  rfl

attribute [local irreducible] OpenTuring.Calculus.ORear.cantorPair ConjectureMachines.cantorPair

private theorem same_zfEq : OpenTuring.Calculus.ORear.zfEq = ConjectureMachines.zfEq := by
  unfold OpenTuring.Calculus.ORear.zfEq ConjectureMachines.zfEq
  simp only [same_cantorPair]

private theorem same_zfMem : OpenTuring.Calculus.ORear.zfMem = ConjectureMachines.zfMem := by
  unfold OpenTuring.Calculus.ORear.zfMem ConjectureMachines.zfMem
  simp only [same_cantorPair]

private theorem same_zfImp : OpenTuring.Calculus.ORear.zfImp = ConjectureMachines.zfImp := by
  unfold OpenTuring.Calculus.ORear.zfImp ConjectureMachines.zfImp
  simp only [same_cantorPair]

private theorem same_zfNot : OpenTuring.Calculus.ORear.zfNot = ConjectureMachines.zfNot := by
  unfold OpenTuring.Calculus.ORear.zfNot ConjectureMachines.zfNot
  simp only [same_cantorPair]

private theorem same_zfAll : OpenTuring.Calculus.ORear.zfAll = ConjectureMachines.zfAll := by
  unfold OpenTuring.Calculus.ORear.zfAll ConjectureMachines.zfAll
  simp only [same_cantorPair]

private theorem same_zfEx : OpenTuring.Calculus.ORear.zfEx = ConjectureMachines.zfEx := by
  unfold OpenTuring.Calculus.ORear.zfEx ConjectureMachines.zfEx
  simp only [same_zfNot, same_zfAll]

private theorem same_zfAnd : OpenTuring.Calculus.ORear.zfAnd = ConjectureMachines.zfAnd := by
  unfold OpenTuring.Calculus.ORear.zfAnd ConjectureMachines.zfAnd
  simp only [same_zfImp, same_zfNot]

private theorem same_axB1 : OpenTuring.Calculus.ORear.axB1 = ConjectureMachines.axB1 := by
  unfold OpenTuring.Calculus.ORear.axB1 ConjectureMachines.axB1
  simp only [same_zfImp]

private theorem same_axB2 : OpenTuring.Calculus.ORear.axB2 = ConjectureMachines.axB2 := by
  unfold OpenTuring.Calculus.ORear.axB2 ConjectureMachines.axB2
  simp only [same_zfImp, same_zfNot]

private theorem same_axB3 : OpenTuring.Calculus.ORear.axB3 = ConjectureMachines.axB3 := by
  unfold OpenTuring.Calculus.ORear.axB3 ConjectureMachines.axB3
  simp only [same_zfImp, same_zfNot]

private theorem same_axB4 : OpenTuring.Calculus.ORear.axB4 = ConjectureMachines.axB4 := by
  unfold OpenTuring.Calculus.ORear.axB4 ConjectureMachines.axB4
  simp only [same_zfImp, same_zfAll]

private theorem same_axB6a : OpenTuring.Calculus.ORear.axB6a = ConjectureMachines.axB6a := by
  unfold OpenTuring.Calculus.ORear.axB6a ConjectureMachines.axB6a
  simp only [same_zfEq, same_zfMem, same_zfImp, same_zfAll, same_zfAnd]

private theorem same_axB6b : OpenTuring.Calculus.ORear.axB6b = ConjectureMachines.axB6b := by
  unfold OpenTuring.Calculus.ORear.axB6b ConjectureMachines.axB6b
  simp only [same_zfImp, same_zfAll]

private theorem same_axB6c : OpenTuring.Calculus.ORear.axB6c = ConjectureMachines.axB6c := by
  unfold OpenTuring.Calculus.ORear.axB6c ConjectureMachines.axB6c
  simp only [same_zfImp, same_zfAll, same_zfEx]

private theorem same_axB7 : OpenTuring.Calculus.ORear.axB7 = ConjectureMachines.axB7 := by
  unfold OpenTuring.Calculus.ORear.axB7 ConjectureMachines.axB7
  simp only [same_zfEq, same_zfEx]

private theorem same_axB8a : OpenTuring.Calculus.ORear.axB8a = ConjectureMachines.axB8a := by
  unfold OpenTuring.Calculus.ORear.axB8a ConjectureMachines.axB8a
  simp only [same_zfEq, same_zfImp]

private theorem same_axB8b : OpenTuring.Calculus.ORear.axB8b = ConjectureMachines.axB8b := by
  unfold OpenTuring.Calculus.ORear.axB8b ConjectureMachines.axB8b
  simp only [same_zfEq, same_zfMem, same_zfImp]

private theorem same_axB8c : OpenTuring.Calculus.ORear.axB8c = ConjectureMachines.axB8c := by
  unfold OpenTuring.Calculus.ORear.axB8c ConjectureMachines.axB8c
  simp only [same_zfEq, same_zfMem, same_zfImp]

private theorem same_axExt : OpenTuring.Calculus.ORear.axExt = ConjectureMachines.axExt := by
  unfold OpenTuring.Calculus.ORear.axExt ConjectureMachines.axExt
  simp only [same_zfEq, same_zfMem, same_zfImp, same_zfAll, same_zfAnd]

private theorem same_axRepRhs : OpenTuring.Calculus.ORear.axRepRhs = ConjectureMachines.axRepRhs := by
  unfold OpenTuring.Calculus.ORear.axRepRhs ConjectureMachines.axRepRhs
  simp only [same_zfMem, same_zfAll, same_zfEx, same_zfAnd]

private theorem same_axRep : OpenTuring.Calculus.ORear.axRep = ConjectureMachines.axRep := by
  unfold OpenTuring.Calculus.ORear.axRep ConjectureMachines.axRep
  simp only [same_zfEq, same_zfMem, same_zfImp, same_zfAll, same_zfEx, same_zfAnd, same_axRepRhs]

private theorem same_axPow : OpenTuring.Calculus.ORear.axPow = ConjectureMachines.axPow := by
  unfold OpenTuring.Calculus.ORear.axPow ConjectureMachines.axPow
  simp only [same_zfMem, same_zfImp, same_zfAll, same_zfEx]

private theorem same_axUni : OpenTuring.Calculus.ORear.axUni = ConjectureMachines.axUni := by
  unfold OpenTuring.Calculus.ORear.axUni ConjectureMachines.axUni
  simp only [same_zfMem, same_zfImp, same_zfAll, same_zfEx, same_zfAnd]

private theorem same_axInfSingleton : OpenTuring.Calculus.ORear.axInfSingleton = ConjectureMachines.axInfSingleton := by
  unfold OpenTuring.Calculus.ORear.axInfSingleton ConjectureMachines.axInfSingleton
  simp only [same_zfEq, same_zfMem, same_zfImp, same_zfAll, same_zfAnd]

private theorem same_axInf : OpenTuring.Calculus.ORear.axInf = ConjectureMachines.axInf := by
  unfold OpenTuring.Calculus.ORear.axInf ConjectureMachines.axInf
  simp only [same_zfMem, same_zfImp, same_zfAll, same_zfEx, same_zfAnd, same_axInfSingleton]

/-- Both presentations generate exactly the same judgments, including on raw codes. -/
theorem orear_provable_iff {n : Nat} :
    OpenTuring.Calculus.ORear.ZFProvable n ↔ ConjectureMachines.ZFProvable n := by
  constructor
  · intro h
    induction h with
    | moot => rw [same_zfEq]; exact .moot
    | mp _ _ hp hi => rw [same_zfImp] at hi; exact .mp hp hi
    | gen x _ hp => rw [same_zfAll]; exact .gen x hp
    | b1 φ ψ χ => rw [same_axB1]; exact .b1 φ ψ χ
    | b2 φ => rw [same_axB2]; exact .b2 φ
    | b3 φ ψ => rw [same_axB3]; exact .b3 φ ψ
    | b4 x φ ψ => rw [same_axB4]; exact .b4 x φ ψ
    | b6a x y z hx hz => rw [same_axB6a]; exact .b6a x y z hx hz
    | b6b x y φ => rw [same_axB6b]; exact .b6b x y φ
    | b6c x φ => rw [same_axB6c]; exact .b6c x φ
    | b7 x y => rw [same_axB7]; exact .b7 x y
    | b8a x y z => rw [same_axB8a]; exact .b8a x y z
    | b8b x y z => rw [same_axB8b]; exact .b8b x y z
    | b8c x y z => rw [same_axB8c]; exact .b8c x y z
    | ext => rw [same_axExt]; exact .ext
    | rep φ => rw [same_axRep]; exact .rep φ
    | pow => rw [same_axPow]; exact .pow
    | uni => rw [same_axUni]; exact .uni
    | inf => rw [same_axInf]; exact .inf
  · intro h
    induction h with
    | moot => rw [← same_zfEq]; exact .moot
    | mp _ _ hp hi => rw [← same_zfImp] at hi; exact .mp hp hi
    | gen x _ hp => rw [← same_zfAll]; exact .gen x hp
    | b1 φ ψ χ => rw [← same_axB1]; exact .b1 φ ψ χ
    | b2 φ => rw [← same_axB2]; exact .b2 φ
    | b3 φ ψ => rw [← same_axB3]; exact .b3 φ ψ
    | b4 x φ ψ => rw [← same_axB4]; exact .b4 x φ ψ
    | b6a x y z hx hz => rw [← same_axB6a]; exact .b6a x y z hx hz
    | b6b x y φ => rw [← same_axB6b]; exact .b6b x y φ
    | b6c x φ => rw [← same_axB6c]; exact .b6c x φ
    | b7 x y => rw [← same_axB7]; exact .b7 x y
    | b8a x y z => rw [← same_axB8a]; exact .b8a x y z
    | b8b x y z => rw [← same_axB8b]; exact .b8b x y z
    | b8c x y z => rw [← same_axB8c]; exact .b8c x y z
    | ext => rw [← same_axExt]; exact .ext
    | rep φ => rw [← same_axRep]; exact .rep φ
    | pow => rw [← same_axPow]; exact .pow
    | uni => rw [← same_axUni]; exact .uni
    | inf => rw [← same_axInf]; exact .inf

theorem orear_iff :
    OpenTuring.Calculus.ORear.ZFInconsistent ↔ ConjectureMachines.ZFInconsistent := by
  unfold OpenTuring.Calculus.ORear.ZFInconsistent ConjectureMachines.ZFInconsistent
  rw [same_zfMem, orear_provable_iff]

end ZF171
