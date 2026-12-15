module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Naturals

import OpenTuring.Theory.ZF.ORear.Internal.Hull.RecursionStep
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets

/-!
# Hull recursion I: attempts and their extension (`OpenTuring.Theory.ZF.ORear.Hull.Recursion`)

Base-offset layout (base `B`): Nat binders `B..B+9` (sing binder `B+8`), pair-membership binders
`B+10, B+11`, attempt binders `B+12..B+16`, attempt variables `B+17, B+18`, `B+30, B+31` for the
adjoined pair, empty-set binder `B+39`. The schematic step relation `Φ` lives in zone `[B, B+40)`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit)

/-- `⟨a, b⟩ ∈ g` (binders `B+10, B+11, B+8`). -/
def fKPmB (g a b B : Nat) : FOFormula :=
  .ex (B + 10) (.and (.mem (B + 10) g) (fKP (B + 10) a b (B + 11) (B + 8)))

/-- Attempt clause 1: `⟨e, Y⟩ ∈ g → Y = c`. -/
def fA2B (g e c B : Nat) : FOFormula :=
  .all (B + 12) (.imp (fKPmB g e (B + 12) B) (.eq (B + 12) c))

/-- Attempt clause 2: `s = {m} → ⟨s, Y'⟩ ∈ g → ∃ Y, ⟨m, Y⟩ ∈ g ∧ Φ(Y, Y')`. -/
def fA3B (g B : Nat) (Φ : Nat → Nat → FOFormula) : FOFormula :=
  .all (B + 15) (.all (B + 16) (.imp (fSing (B + 16) (B + 15) (B + 8))
    (.all (B + 13) (.imp (fKPmB g (B + 16) (B + 13) B)
      (.ex (B + 12) (.and (fKPmB g (B + 15) (B + 12) B) (Φ (B + 12) (B + 13))))))))

/-- `g` is an attempt. -/
def fAttB (g e c B : Nat) (Φ : Nat → Nat → FOFormula) : FOFormula :=
  .and (fA2B g e c B) (fA3B g B Φ)

/-- `g' = g ∪ {q0}` (binder `B+31`). -/
def fAdjB (g' g q0 B : Nat) : FOFormula :=
  .all (B + 31) (.iff (.mem (B + 31) g') (.or (.mem (B + 31) g) (.eq (B + 31) q0)))

namespace H

theorem hyp7 {Γ : List FOFormula} {a b c d e f g φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: g :: φ :: Γ) φ :=
  ND.weaken1 hyp6

theorem hyp8 {Γ : List FOFormula} {a b c d e f g i φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: g :: i :: φ :: Γ) φ :=
  ND.weaken1 hyp7

theorem hyp9 {Γ : List FOFormula} {a b c d e f g i j φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: g :: i :: j :: φ :: Γ) φ :=
  ND.weaken1 hyp8

theorem emptyNeSing (Γ : List FOFormula) (e s x z1 z2 : Nat) (h1 : e ≠ z1) (h2 : x ≠ z1)
    (h3 : s ≠ z2) (h4 : x ≠ z2) :
    ND ZFAx Γ (.imp (fEmpty e z1) (.imp (fSing s x z2) (.not (.eq e s)))) :=
  NDP.retract (Internal.Hull.H.emptyNeSing (Γ.map toFormulaP) e s x z1 z2 h1 h2 h3 h4)

theorem kpm_mono (Γ : List FOFormula) (B g' g q0 a b : Nat)
    (h1 : g' ≠ B + 8 ∧ g' ≠ B + 10 ∧ g' ≠ B + 11 ∧ g' ≠ B + 31)
    (h2 : g ≠ B + 8 ∧ g ≠ B + 10 ∧ g ≠ B + 11 ∧ g ≠ B + 31)
    (h3 : q0 ≠ B + 8 ∧ q0 ≠ B + 10 ∧ q0 ≠ B + 11 ∧ q0 ≠ B + 31)
    (h4 : a ≠ B + 8 ∧ a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 31)
    (h5 : b ≠ B + 8 ∧ b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 31) :
    ND ZFAx Γ (.imp (fAdjB g' g q0 B) (.imp (fKPmB g a b B) (fKPmB g' a b B))) :=
  NDP.retract (Internal.Hull.H.kpm_mono (Γ.map toFormulaP) B g' g q0 a b h1 h2 h3 h4 h5)

theorem kpm_cases (Γ : List FOFormula) (B g' g q0 a b : Nat)
    (h1 : g' ≠ B + 8 ∧ g' ≠ B + 10 ∧ g' ≠ B + 11 ∧ g' ≠ B + 31)
    (h2 : g ≠ B + 8 ∧ g ≠ B + 10 ∧ g ≠ B + 11 ∧ g ≠ B + 31)
    (h3 : q0 ≠ B + 8 ∧ q0 ≠ B + 10 ∧ q0 ≠ B + 11 ∧ q0 ≠ B + 31)
    (h4 : a ≠ B + 8 ∧ a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 31)
    (h5 : b ≠ B + 8 ∧ b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 31) :
    ND ZFAx Γ (.imp (fAdjB g' g q0 B) (.imp (fKPmB g' a b B)
      (.or (fKPmB g a b B) (fKP q0 a b (B + 11) (B + 8))))) :=
  NDP.retract (Internal.Hull.H.kpm_cases (Γ.map toFormulaP) B g' g q0 a b h1 h2 h3 h4 h5)

theorem kpm_empty (Γ : List FOFormula) (B e a b : Nat)
    (h4 : e ≠ B + 8 ∧ e ≠ B + 10 ∧ e ≠ B + 11 ∧ e ≠ B + 39)
    (h5 : a ≠ B + 10 ∧ a ≠ B + 11 ∧ a ≠ B + 8 ∧ a ≠ B + 39)
    (h6 : b ≠ B + 10 ∧ b ≠ B + 11 ∧ b ≠ B + 8 ∧ b ≠ B + 39) :
    ND ZFAx Γ (.imp (fEmpty e (B + 39)) (.not (fKPmB e a b B))) :=
  NDP.retract (Internal.Hull.H.kpm_empty (Γ.map toFormulaP) B e a b h4 h5 h6)

/-- Extension of attempts, clause 1. Variables: `g = B+17`, `g' = B+18`, `q0 = B+30`, `s = B+3`. -/
theorem extA2 (kB : BasicSetsKit) (Γ : List FOFormula) (B e c n Y' : Nat) (he : e < B) (hc : c < B)
    (hn : n < B + 8) (hY : Y' = B + 38) :
    ND ZFAx Γ (.imp (fEmpty e (B + 39)) (.imp (fSing (B + 3) n (B + 8))
      (.imp (fKP (B + 30) (B + 3) Y' (B + 11) (B + 8)) (.imp (fAdjB (B + 18) (B + 17) (B + 30) B)
        (.imp (fA2B (B + 17) e c B) (fA2B (B + 18) e c B)))))) :=
  NDP.retract (Internal.Hull.H.extA2 (liftBasicSetsKit kB) (Γ.map toFormulaP) B e c n Y' he hc hn
    hY)

/-- Extension of attempts, clause 2. -/
theorem extA3 (kB : BasicSetsKit) (Γ : List FOFormula) (B e c : Nat) (_he : e < B) (_hc : c < B)
    (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fSing (B + 3) B (B + 8))
      (.imp (fKP (B + 30) (B + 3) (B + 38) (B + 11) (B + 8)) (.imp (fAdjB (B + 18) (B + 17) (B +
        30) B)
        (.imp (fKPmB (B + 17) B (B + 37) B) (.imp (Φ.f (B + 37) (B + 38))
          (.imp (fA3B (B + 17) B Φ.f) (fA3B (B + 18) B Φ.f))))))) :=
  NDP.retract (Internal.Hull.H.extA3 (liftBasicSetsKit kB) (Γ.map toFormulaP) B e c _he _hc _hec
    Φ.toSchema)

/-- Extending an attempt by one step: `⟨n,Y⟩ ∈ g, Φ(Y,Y'), s = {n}` gives an attempt containing
`⟨s, Y'⟩`. Here `n = B`, `Y = B+37`, `Y' = B+38`, `s = B+3`, `g = B+17`, `g' = B+18`. -/
theorem attExt (kB : BasicSetsKit) (Γ : List FOFormula) (B e c : Nat) (he : e < B) (hc : c < B)
    (hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fEmpty e (B + 39)) (.imp (fAttB (B + 17) e c B Φ.f)
      (.imp (fKPmB (B + 17) B (B + 37) B) (.imp (Φ.f (B + 37) (B + 38))
        (.imp (fSing (B + 3) B (B + 8))
          (.ex (B + 18) (.and (fAttB (B + 18) e c B Φ.f) (fKPmB (B + 18) (B + 3) (B +
            38) B)))))))) :=
  NDP.retract (Internal.Hull.H.attExt (liftBasicSetsKit kB) (Γ.map toFormulaP) B e c he hc hec
    Φ.toSchema)

/-- The base attempt `{⟨e, c⟩}`. -/
theorem attBase (kB : BasicSetsKit) (Γ : List FOFormula) (B e c : Nat) (he : e < B) (hc : c < B)
    (_hec : e ≠ c) (Φ : Sch2 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fEmpty e (B + 39))
      (.ex (B + 17) (.and (fAttB (B + 17) e c B Φ.f) (fKPmB (B + 17) e c B)))) :=
  NDP.retract (Internal.Hull.H.attBase (liftBasicSetsKit kB) (Γ.map toFormulaP) B e c he hc _hec
    Φ.toSchema)

end H

end OpenTuring.Theory.ZF.ORear
