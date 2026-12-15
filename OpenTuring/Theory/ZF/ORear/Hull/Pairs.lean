module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.SetOperations

import OpenTuring.Theory.ZF.ORear.Internal.Hull.Pairs
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-!
# Hull infrastructure III: Kuratowski pairs, unions, indexed unions
(`OpenTuring.Theory.ZF.ORear.Hull.Pairs`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP liftBasicSetsKit toFormulaP)

namespace H

theorem eqSub' {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (he : ND ZFAx Γ (.eq x y))
    (hφ : ND ZFAx Γ φ) : ND ZFAx Γ ψ :=
  heq ▸ ND.eqSubst hbx hby he hφ

theorem mp5 {Γ : List FOFormula} {φ₁ φ₂ φ₃ φ₄ φ₅ ψ : FOFormula}
    (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ ψ))))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) (d : ND ZFAx Γ φ₄)
    (e : ND ZFAx Γ φ₅) : ND ZFAx Γ ψ :=
  .impE (.impE (.impE (.impE (.impE h a) b) c) d) e

theorem mp6 {Γ : List FOFormula} {φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ ψ : FOFormula}
    (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ (.imp φ₅ (.imp φ₆ ψ)))))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) (d : ND ZFAx Γ φ₄)
    (e : ND ZFAx Γ φ₅) (f : ND ZFAx Γ φ₆) : ND ZFAx Γ ψ :=
  .impE (.impE (.impE (.impE (.impE (.impE h a) b) c) d) e) f

theorem kpEx (kB : BasicSetsKit) (Γ : List FOFormula) (q a b t z : Nat)
    (h1 : q ≠ a) (h2 : q ≠ b) (h3 : q ≠ t) (h4 : q ≠ z) (h5 : t ≠ a) (h6 : t ≠ b) (h7 : t ≠ z)
    (h8 : z ≠ a) (h9 : z ≠ b) :
    ND ZFAx Γ (.ex q (fKP q a b t z)) :=
  NDP.retract (Internal.Hull.H.kpEx (liftBasicSetsKit kB) (Γ.map toFormulaP) q a b t z h1 h2 h3
    h4 h5 h6 h7 h8 h9)

theorem kp_inj1 (kB : BasicSetsKit) (Γ : List FOFormula) (q a a' b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h3 : t ≠ a') (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h9 : z ≠ a') (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a' b' t z) (.eq a a'))) :=
  NDP.retract (Internal.Hull.H.kp_inj1 (liftBasicSetsKit kB) (Γ.map toFormulaP) q a a' b b' t z
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)

theorem kp_inj2aux (kB : BasicSetsKit) (Γ : List FOFormula) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.or (.eq b a) (.eq b b')))) :=
  NDP.retract (Internal.Hull.H.kp_inj2aux (liftBasicSetsKit kB) (Γ.map toFormulaP) q a b b' t z
    h1 h2 h4 h5 h6 h7 h8 h10 h11)

theorem kp_inj2 (kB : BasicSetsKit) (Γ : List FOFormula) (q a b b' t z : Nat)
    (h1 : t ≠ q) (h2 : t ≠ a) (h4 : t ≠ b) (h5 : t ≠ b') (h6 : t ≠ z)
    (h7 : z ≠ q) (h8 : z ≠ a) (h10 : z ≠ b) (h11 : z ≠ b') :
    ND ZFAx Γ (.imp (fKP q a b t z) (.imp (fKP q a b' t z) (.eq b b'))) :=
  NDP.retract (Internal.Hull.H.kp_inj2 (liftBasicSetsKit kB) (Γ.map toFormulaP) q a b b' t z h1
    h2 h4 h5 h6 h7 h8 h10 h11)

theorem binUnionEx (kB : BasicSetsKit) (Γ : List FOFormula) (r a b t : Nat)
    (h1 : r ≠ a) (h2 : r ≠ b) (h3 : r ≠ t) (h4 : t ≠ a) (h5 : t ≠ b) :
    ND ZFAx Γ (.ex r (.all t (.iff (.mem t r) (.or (.mem t a) (.mem t b))))) :=
  NDP.retract (Internal.Hull.H.binUnionEx (liftBasicSetsKit kB) (Γ.map toFormulaP) r a b t h1 h2
    h3 h4 h5)

theorem adjoinEx (kB : BasicSetsKit) (Γ : List FOFormula) (g' g q t : Nat)
    (h1 : g' ≠ g) (h2 : g' ≠ q) (h3 : g' ≠ t) (h4 : t ≠ g) (h5 : t ≠ q) :
    ND ZFAx Γ (.ex g' (.all t (.iff (.mem t g') (.or (.mem t g) (.eq t q))))) :=
  NDP.retract (Internal.Hull.H.adjoinEx (liftBasicSetsKit kB) (Γ.map toFormulaP) g' g q t h1 h2
    h3 h4 h5)

end H

end OpenTuring.Theory.ZF.ORear
