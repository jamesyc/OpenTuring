/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Stages.Laws
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateSyntax

/-! Transport stage kits between ordinary and schematic derivations. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

/-- Five pure fields depend only on the stage kit; the schema providers may
mention extra predicates and are chosen separately by each consumer. -/
def stagesKitWith (s : StagesKit) (coll : CollWFStmtP) (minWit : MinWitStmtP) :
    StagesKitP where
  shift := fun _Γ K K' x h1 h2 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (s.shift [] K K' x h1 h2))
  nonempty := fun _Γ K x h1 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (s.nonempty [] K x h1))
  notSelf := fun _Γ K x h1 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (s.notSelf [] K x h1))
  elem := fun _Γ K x y h1 h2 h3 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (s.elem [] K x y h1 h2 h3))
  set := fun _Γ K c u h1 h2 h3 =>
    NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure)
      (s.set [] K c u h1 h2 h3))
  coll := coll
  minWit := minWit

def schematicColl (kB : BasicSetsKitP) : CollWFStmtP :=
  fun _Γ K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw =>
    NDP.weakenNil
      (ZFStagesP.coll_core kB K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw)

def schematicMinWit (kB : BasicSetsKitP) : MinWitStmtP :=
  fun _Γ K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw =>
    NDP.weakenNil
      (ZFStagesP.minwit_core kB K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw)

/-- Keep the arithmetic consumer's schematic trees available for inspection. -/
def stagesKitP (kB : BasicSetsKitP) : StagesKitP :=
  stagesKitWith (stagesKit kB.retract) (schematicColl kB) (schematicMinWit kB)

/-- The ordinary hull can pass through the predicate syntax without forfeiting
the caller's Collection and minimal-witness proofs for pure instances. -/
def liftStagesKit (b : BasicSetsKit) (s : StagesKit) : StagesKitP := by
  refine stagesKitWith s ?_ ?_
  · intro Γ K X W p w ψ hX hW hp hw hψK hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw
    by_cases h : ψ.isPure = true
    · rw [← FOFormulaP.toFormulaP_erase h] at hψK hψW hψX hψp hψw ⊢
      have d := s.coll [] K X W p w ψ.erase hX hW hp hw (by simpa using hψK)
        hXW hXp hXw hWp hWw hpw (by simpa using hψW) (by simpa using hψX)
        (by simpa using hψp) (by simpa using hψw)
      exact NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure) d)
    · exact schematicColl (liftBasicSetsKit b) Γ K X W p w ψ hX hW hp hw hψK
        hXW hXp hXw hWp hWw hpw hψW hψX hψp hψw
  · intro Γ K w v H S ψ hw hv hH hS hψK hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw
    by_cases h : ψ.isPure = true
    · rw [← FOFormulaP.toFormulaP_erase h] at hψK hψv hψH hψS hψw ⊢
      rw [toFormulaP_subst]
      have d := s.minWit [] K w v H S ψ.erase hw hv hH hS (by simpa using hψK)
        hwv hwH hwS hvH hvS hHS (by simpa using hψv) (by simpa using hψH)
        (by simpa using hψS) (by simpa using hψw)
      exact NDP.weakenNil (NDP.ofPure (fun _ => ZFAxP.ofPure) d)
    · exact schematicMinWit (liftBasicSetsKit b) Γ K w v H S ψ hw hv hH hS hψK
        hwv hwH hwS hvH hvS hHS hψv hψH hψS hψw

end OpenTuring.Theory.ZF.ORear.Internal.Hull
