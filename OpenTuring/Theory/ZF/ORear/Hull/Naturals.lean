module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.IndexedUnions

public import OpenTuring.Theory.ZF.ORear.Internal.Hull.Naturals
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets

/-!
# Hull infrastructure V: Zermelo naturals and induction (`OpenTuring.Theory.ZF.ORear.Hull.Naturals`)

Base-offset convention: all binders of the macros below are `B + i`; free arguments are `< B`.
Schematic formulas are passed as Lean functions (`Sch1`/`Sch2`) that commute with substitution of
variables `≥ B`, so hygiene computations stay decidable by `omega`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit)
open scoped OpenTuring.ClassicalProof.Named.ArithmeticSimp

/-- Choice-free arithmetic side-condition discharger: splits `∧`/`∨` goals structurally before
calling `omega` (`omega` on goals with `∧` under `∨` may use `Classical.choice`). -/
scoped syntax "odisch" : tactic

scoped macro_rules
  | `(tactic| odisch) => `(tactic| first
      | (apply And.intro <;> odisch)
      | (apply Or.inl; odisch)
      | (apply Or.inr; odisch)
      | omega)

/-- `hyg` with the choice-free discharger `odisch`. -/
scoped syntax "hygs" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

scoped macro_rules
  | `(tactic| hygs) => `(tactic| hygs [])
  | `(tactic| hygs [$xs,*]) => `(tactic| (simp (disch := odisch) only [FOFormula.subst,
      FOFormula.hasBound, FOFormula.hasFree, FOFormula.usesVar, natEq, Nat.add_left_cancel_iff, OpenTuring.ClassicalProof.Named.ArithmeticSimp.add_eq_self, OpenTuring.ClassicalProof.Named.ArithmeticSimp.self_eq_add,
      Nat.reduceEqDiff,
      ite_eq_left, ite_eq_right,
        ↓reduceIte,
      Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self, List.forall_mem_cons,
      List.not_mem_nil, false_implies, forall_const, and_true, true_and, and_self,
      implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true, $xs,*]))

/-- A unary schematic formula, used only at arguments in the zone `[L, H)` or the safe variables
`s1, s2`; substituting a zone variable `x` by a zone/safe variable `y` only acts on the argument. -/
structure Sch1 (L H s1 s2 : Nat) where
  f : Nat → FOFormula
  subst : ∀ a x y, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → L ≤ x → x < H →
    (L ≤ y ∧ y < H ∨ y = s1 ∨ y = s2) → (f a).subst x y = f (if a = x then y else a)
  bound : ∀ a v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ v ∧ v < H ∨ v = s1 ∨ v = s2) →
    (f a).hasBound v = false
  free : ∀ a v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → L ≤ v → v < H → v ≠ a →
    (f a).hasFree v = false

/-- Binary version of `Sch1`. -/
structure Sch2 (L H s1 s2 : Nat) where
  f : Nat → Nat → FOFormula
  subst : ∀ a b x y, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    L ≤ x → x < H → (L ≤ y ∧ y < H ∨ y = s1 ∨ y = s2) →
    (f a b).subst x y = f (if a = x then y else a) (if b = x then y else b)
  bound : ∀ a b v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    (L ≤ v ∧ v < H ∨ v = s1 ∨ v = s2) → (f a b).hasBound v = false
  free : ∀ a b v, (L ≤ a ∧ a < H ∨ a = s1 ∨ a = s2) → (L ≤ b ∧ b < H ∨ b = s1 ∨ b = s2) →
    L ≤ v → v < H → v ≠ a → v ≠ b → (f a b).hasFree v = false

/-- `W` is inductive: `e ∈ W ∧ ∀ x' ∈ W, ∀ s', s' = {x'} → s' ∈ W`. -/
def fIndB (W e B : Nat) : FOFormula :=
  .and (.mem e W) (.all (B + 5) (.imp (.mem (B + 5) W)
    (.all (B + 6) (.imp (fSing (B + 6) (B + 5) (B + 8)) (.mem (B + 6) W)))))

/-- Zermelo naturals: `e ∈ N`, `N` closed under singletons, `N ⊆` every inductive set. -/
def fNatB (N e B : Nat) : FOFormula :=
  .and (.mem e N) (.and
    (.all (B + 2) (.imp (.mem (B + 2) N)
      (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (.mem (B + 3) N)))))
    (.all B (.imp (.mem B N) (.all (B + 1) (.imp (fIndB (B + 1) e B) (.mem B (B + 1)))))))

/-- Carry the supplied substitution and freshness laws into schematic syntax. -/
def Sch1.toSchema {L U s t : Nat} (P : Sch1 L U s t) : Internal.Hull.Sch1 L U s t where
  f a := toFormulaP (P.f a)
  subst a x y ha hx hxu hy := by
    rw [Internal.Hull.toFormulaP_subst, P.subst a x y ha hx hxu hy]
  bound a v ha hv := by simpa only [Internal.Hull.toFormulaP_hasBound] using P.bound a v ha hv
  free a v ha hv hu ne := by
    simpa only [Internal.Hull.toFormulaP_hasFree] using P.free a v ha hv hu ne

def Sch2.toSchema {L U s t : Nat} (R : Sch2 L U s t) : Internal.Hull.Sch2 L U s t where
  f a b := toFormulaP (R.f a b)
  subst a b x y ha hb hx hxu hy := by
    rw [Internal.Hull.toFormulaP_subst, R.subst a b x y ha hb hx hxu hy]
  bound a b v ha hb hv := by
    simpa only [Internal.Hull.toFormulaP_hasBound] using R.bound a b v ha hb hv
  free a b v ha hb hv hu na nb := by
    simpa only [Internal.Hull.toFormulaP_hasFree] using R.free a b v ha hb hv hu na nb

namespace H

theorem wk2 {Γ : List FOFormula} {a b φ : FOFormula} (d : ND ZFAx Γ φ) : ND ZFAx (a :: b :: Γ) φ :=
  ND.weaken1 (ND.weaken1 d)

theorem natEx (kB : BasicSetsKit) (Γ : List FOFormula) (B N e : Nat) (hN : N < B) (he : e < B)
    (hNe : N ≠ e) : ND ZFAx Γ (.ex N (fNatB N e B)) :=
  NDP.retract (Internal.Hull.H.natEx (liftBasicSetsKit kB) (Γ.map toFormulaP) B N e hN he hNe)

/-- Induction over Zermelo naturals for a schematic unary formula `φ`. -/
theorem natInd (kB : BasicSetsKit) (Γ : List FOFormula) (B N e : Nat) (hN : N < B) (he : e < B)
    (_hNe : N ≠ e) (φ : Sch1 B (B + 8) e e) :
    ND ZFAx Γ (.imp (fNatB N e B) (.imp (φ.f e)
      (.imp (.all (B + 2) (.imp (.mem (B + 2) N) (.imp (φ.f (B + 2))
          (.all (B + 3) (.imp (fSing (B + 3) (B + 2) (B + 8)) (φ.f (B + 3)))))))
        (.all B (.imp (.mem B N) (φ.f B)))))) :=
  NDP.retract (Internal.Hull.H.natInd (liftBasicSetsKit kB) (Γ.map toFormulaP) B N e hN he _hNe
    φ.toSchema)

end H

end OpenTuring.Theory.ZF.ORear
