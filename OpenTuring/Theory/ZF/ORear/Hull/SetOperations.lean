module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Basic

import OpenTuring.Theory.ZF.ORear.Internal.Hull.Sets
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-!
# Hull infrastructure II: extensional uniqueness, singletons, Kuratowski pairs, unions
(`OpenTuring.Theory.ZF.ORear.Hull.SetOperations`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP liftBasicSetsKit toFormulaP)

namespace H

/-- Two sets with the same membership characterisation are equal. -/
theorem charExt (kB : BasicSetsKit) (Γ : List FOFormula) (s s' z : Nat) (φ : FOFormula)
    (h1 : z ≠ s) (h2 : z ≠ s') (_hs : φ.usesVar s = false) (_hs' : φ.usesVar s' = false) :
    ND ZFAx Γ (.imp (.all z (.iff (.mem z s) φ)) (.imp (.all z (.iff (.mem z s') φ)) (.eq s s'))) :=
  NDP.retract (Internal.Hull.H.charExt (liftBasicSetsKit kB) (Γ.map toFormulaP) s s' z
    (toFormulaP φ) h1 h2 (by simpa using _hs) (by simpa using _hs'))

theorem sing_self (Γ : List FOFormula) (s x z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.mem x s)) :=
  NDP.retract (Internal.Hull.H.sing_self (Γ.map toFormulaP) s x z h1 h2)

theorem sing_mem (Γ : List FOFormula) (s x z y : Nat) (_h1 : y ≠ z) (h2 : s ≠ z) (h3 : x ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (.mem y s) (.eq y x))) :=
  NDP.retract (Internal.Hull.H.sing_mem (Γ.map toFormulaP) s x z y _h1 h2 h3)

theorem sing_inj (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (fSing s y z) (.eq x y))) :=
  NDP.retract (Internal.Hull.H.sing_inj (Γ.map toFormulaP) s x y z h1 h2 h3)

theorem sing_ext (kB : BasicSetsKit) (Γ : List FOFormula) (s s' x z : Nat) (h1 : z ≠ s) (h2 : z ≠
    s')
    (h3 : z ≠ x) (h4 : s ≠ x) (h5 : s' ≠ x) :
    ND ZFAx Γ (.imp (fSing s x z) (.imp (fSing s' x z) (.eq s s'))) :=
  NDP.retract (Internal.Hull.H.sing_ext (liftBasicSetsKit kB) (Γ.map toFormulaP) s s' x z h1 h2
    h3 h4 h5)

theorem upair_ext (kB : BasicSetsKit) (Γ : List FOFormula) (s s' x y z : Nat) (h1 : z ≠ s) (h2 : z ≠
    s')
    (h3 : z ≠ x) (h4 : z ≠ y) (h5 : s ≠ x) (h6 : s ≠ y) (h7 : s' ≠ x) (h8 : s' ≠ y) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.imp (fUPair s' x y z) (.eq s s'))) :=
  NDP.retract (Internal.Hull.H.upair_ext (liftBasicSetsKit kB) (Γ.map toFormulaP) s s' x y z h1
    h2 h3 h4 h5 h6 h7 h8)

theorem upair_memL (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.mem x s)) :=
  NDP.retract (Internal.Hull.H.upair_memL (Γ.map toFormulaP) s x y z h1 h2 h3)

theorem upair_memR (Γ : List FOFormula) (s x y z : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.mem y s)) :=
  NDP.retract (Internal.Hull.H.upair_memR (Γ.map toFormulaP) s x y z h1 h2 h3)

theorem upair_mem (Γ : List FOFormula) (s x y z v : Nat) (h1 : s ≠ z) (h2 : x ≠ z) (h3 : y ≠ z)
    (_h4 : v ≠ z) :
    ND ZFAx Γ (.imp (fUPair s x y z) (.imp (.mem v s) (.or (.eq v x) (.eq v y)))) :=
  NDP.retract (Internal.Hull.H.upair_mem (Γ.map toFormulaP) s x y z v h1 h2 h3 _h4)

theorem empty_mem (Γ : List FOFormula) (e z v : Nat) (h1 : e ≠ z) (_h2 : v ≠ z) :
    ND ZFAx Γ (.imp (fEmpty e z) (.not (.mem v e))) := by
  refine ofNil (.impI ?_)
  exact allE' (x := z) (y := v) (by hyg) (by hyg) (by hyg) ND.hyp0

theorem empty_ne_sing (Γ : List FOFormula) (e s x z : Nat) (h1 : e ≠ z) (h2 : s ≠ z)
    (h3 : x ≠ z) :
    ND ZFAx Γ (.imp (fEmpty e z) (.imp (fSing s x z) (.not (.eq e s)))) :=
  NDP.retract (Internal.Hull.H.empty_ne_sing (Γ.map toFormulaP) e s x z h1 h2 h3)

end H

end OpenTuring.Theory.ZF.ORear
