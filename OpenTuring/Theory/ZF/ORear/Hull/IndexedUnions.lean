module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Pairs

import OpenTuring.Theory.ZF.ORear.Internal.Hull.Unions
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-!
# Hull infrastructure IV: indexed unions, renaming helpers (`OpenTuring.Theory.ZF.ORear.Hull.IndexedUnions`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP liftBasicSetsKit toFormulaP)

namespace H

theorem hyp4 {Γ : List FOFormula} {a b c d φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem hyp5 {Γ : List FOFormula} {a b c d e φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))))

theorem hyp6 {Γ : List FOFormula} {a b c d e f φ : FOFormula} :
    ND ZFAx (a :: b :: c :: d :: e :: f :: φ :: Γ) φ :=
  .hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

/-- Rename the bound variable of an existential to a variable unused in the body. -/
theorem exRen {Γ : List FOFormula} {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hy : φ.usesVar y = false) (heq : φ.subst x y = ψ) (d : ND ZFAx Γ (.ex x φ)) :
    ND ZFAx Γ (.ex y ψ) := by
  have h := ND.alphaRename_nil (Ax := ZFAx) (x := x) (y := y) (φ := .not φ)
    (by simp [FOFormula.hasBound, hbx]) (by simp [FOFormula.usesVar, hy])
  have h2 : ND ZFAx Γ (.iff (.ex x φ) (.ex y (φ.subst x y))) :=
    ND.notCongr (ND.weakenNil h)
  rw [heq] at h2
  exact .impE (ND.iffEL h2) d

/-- Indexed union: if every `x ∈ A` has a set `{w : R}`, then `⋃_{x∈A} {w : R}` exists. -/
theorem iunion (kB : BasicSetsKit) (Γ : List FOFormula) (A M x w m : Nat) (R : FOFormula)
    (h1 : A ≠ M) (h2 : A ≠ x) (h3 : A ≠ w) (h4 : A ≠ m) (h5 : M ≠ x) (h6 : M ≠ w) (h7 : M ≠ m)
    (h8 : x ≠ w) (h9 : x ≠ m) (h10 : w ≠ m)
    (hRM : R.usesVar M = false) (hRm : R.usesVar m = false)
    (hRx : R.hasBound x = false) (_hRw : R.hasBound w = false) :
    ND ZFAx Γ (.imp (.all x (.imp (.mem x A) (.ex m (.all w (.iff (.mem w m) R)))))
      (.ex M (.all w (.iff (.mem w M) (.ex x (.and (.mem x A) R)))))) :=
  NDP.retract (Internal.Hull.H.iunion (liftBasicSetsKit kB) (Γ.map toFormulaP) A M x w m
    (toFormulaP R) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by simpa using hRM) (by simpa using hRm)
    (by simpa using hRx) (by simpa using _hRw))

end H

end OpenTuring.Theory.ZF.ORear
