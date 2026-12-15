/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateSchemas
public import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

/-! Transport an externally supplied set kit to schematic proofs. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

/-- Use the supplied ordinary kit for every predicate-independent field. The
caller controls the two schema instances, which may contain predicates. -/
def basicSetsKitWith (kB : BasicSetsKit) (sepP : SepStmtP) (repP : RepStmtP) :
    BasicSetsKitP where
  ext := fun _Γ a b z hza hzb =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.ext [] a b z hza hzb))
  sep := sepP
  rep := repP
  pow := fun _Γ a p z t h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.pow [] a p z t h1 h2 h3 h4 h5 h6))
  union := fun _Γ a u z y h1 h2 h3 h4 h5 h6 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.union [] a u z y h1 h2 h3 h4 h5 h6))
  empty := fun _Γ e z hez =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.empty [] e z hez))
  pair := fun _Γ s x y z h1 h2 h3 h4 h5 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.pair [] s x y z h1 h2 h3 h4 h5))
  inf := fun _Γ x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (kB.inf [] x y a z b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10))

/-- When the schema is pure, use the caller's actual Separation proof.
Only genuinely predicate-bearing formulas require the schematic derivation. -/
def liftSep (sep : SepStmt) : SepStmtP := by
  intro Γ a b z φ hab haz hbz hφb hφz
  by_cases hp : φ.isPure = true
  · rw [← FOFormulaP.toFormulaP_erase hp] at hφb hφz ⊢
    have d := sep [] a b z φ.erase hab haz hbz
      (by simpa only [toFormulaP_usesVar] using hφb)
      (by simpa only [toFormulaP_hasBound] using hφz)
    exact NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure) d)
  · exact sepStmt Γ a b z φ hab haz hbz hφb hφz

def liftRep (rep : RepStmt) : RepStmtP := by
  intro Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz
  by_cases hp : R.isPure = true
  · rw [← FOFormulaP.toFormulaP_erase hp] at hRb hRy hRbx hRbz ⊢
    have d := rep [] a b x y z R.erase hab hax hay haz hbx hby hbz hxy hxz hyz
      (by simpa only [toFormulaP_usesVar] using hRb)
      (by simpa only [toFormulaP_usesVar] using hRy)
      (by simpa only [toFormulaP_hasBound] using hRbx)
      (by simpa only [toFormulaP_hasBound] using hRbz)
    exact NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure) d)
  · exact repStmt Γ a b x y z R hab hax hay haz hbx hby hbz hxy hxz hyz hRb hRy hRbx hRbz

/-- For ordinary consumers only: preserve all eight kit inputs on pure
instances. This is not the kit used to compute arithmetic proof bounds. -/
def liftBasicSetsKit (kB : BasicSetsKit) : BasicSetsKitP :=
  basicSetsKitWith kB (liftSep kB.sep) (liftRep kB.rep)

end OpenTuring.Theory.ZF.ORear.Internal.Hull
