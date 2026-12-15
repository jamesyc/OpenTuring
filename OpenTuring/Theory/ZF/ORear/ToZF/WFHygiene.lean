module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.ToZF.Interfaces

/-! Freshness and substitution for the named well-foundedness formula. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named

theorem fWF_usesVar {K v x : Nat} (hxv : x ≠ v) (hx : x < K) : (fWF K v).usesVar x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.usesVar, natEq_false_of_ne hxv,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem fWF_hasFree {K v x : Nat} (hxv : x ≠ v) (hx : x < K) : (fWF K v).hasFree x = false :=
  FOFormula.hasFree_eq_false_of_usesVar (fWF_usesVar hxv hx)

theorem fWF_hasBound {K v x : Nat} (hx : x < K) : (fWF K v).hasBound x = false := by
  have h0 : x ≠ K := by omega
  have h1 : x ≠ K + 1 := by omega
  have h2 : x ≠ K + 1 + 1 := by omega
  have h3 : x ≠ K + 1 + 2 := by omega
  have h4 : x ≠ K + 1 + 3 := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.hasBound,
    natEq_false_of_ne h0, natEq_false_of_ne h1, natEq_false_of_ne h2, natEq_false_of_ne h3,
    natEq_false_of_ne h4]

theorem fWF_subst_ne {K v x : Nat} (y : Nat) (hxv : x ≠ v) (hx : x < K) :
    (fWF K v).subst x y = fWF K v :=
  FOFormula.subst_noop _ (fWF_usesVar hxv hx)

theorem fWF_subst_self {K x : Nat} (y : Nat) (hx : x < K) :
    (fWF K x).subst x y = fWF K y := by
  have h0 : K ≠ x := by omega
  have h1 : K + 1 ≠ x := by omega
  have h2 : K + 1 + 1 ≠ x := by omega
  have h3 : K + 1 + 2 ≠ x := by omega
  have h4 : K + 1 + 3 ≠ x := by omega
  simp [fWF, fIsHier, fRegOn, fSub, FOFormula.subst, h0, h1, h2, h3, h4]

end OpenTuring.Theory.ZF.ORear
