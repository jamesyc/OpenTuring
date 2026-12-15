/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Stages.WellFounded

/-! Scott collection and minimal witnesses over the same schematic least-stage proofs. -/

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear

namespace ZFStagesP

variable {Ax : FOFormulaP → Prop}

def hier_shift (B B' h : Nat) {Γ : List FOFormulaP} (d : NDP ZFAxP Γ (fIsHierP B h))
    (hh : B + 4 ≤ h := by omega) (hh' : B' + 4 ≤ h := by omega) : NDP ZFAxP Γ (fIsHierP B' h) :=
  app1 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (ZFStages.hier_shift_core B B' (B + B' + h +
    5) h hh hh' (by omega) (by omega) (by omega))) d

def hier_t3 (kB : BasicSetsKitP) (B H S x y : Nat) {Γ : List FOFormulaP}
    (dH : NDP ZFAxP Γ (fIsHierP B H)) (dS : NDP ZFAxP Γ (.mem S H)) (dx : NDP ZFAxP Γ (.mem x S))
    (dy : NDP ZFAxP Γ (.mem y x))
    (hH : B + 4 ≤ H := by omega) (hS : B + 4 ≤ S := by omega) (hx : B + 4 ≤ x := by omega)
    (hy : B + 4 ≤ y := by omega) :
    NDP ZFAxP Γ (.mem y S) :=
  app4 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (ZFStages.hier_t3_core
    kB.retract B (B + 4 + H + S + x +
    y) H S x y hH (by omega) hS hx hy (by omega) (by omega) (by omega) (by omega))) dH dS dx dy

def wfset (kB : BasicSetsKitP) (K c u : Nat) {Γ : List FOFormulaP}
    (d : NDP ZFAxP Γ (.all u (.imp (.mem u c) (fWFP K u))))
    (hc : K + 5 ≤ c := by omega) (hu : u < K ∨ K + 5 ≤ u := by omega) (hcu : c ≠ u := by omega) :
    NDP ZFAxP Γ (fWFP K c) :=
  app1 (NDP.ofPure (fun _ => ZFAxP.ofPure)
    (ZFStages.wfset_core
    kB.retract K (K + 5 + c +
    u) c u hc hu hcu (by omega) (by omega) (by omega))) d

def uni_iff (U a z y v : Nat) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) :
    NDP Ax Γ (.iff (.mem v U) (.ex y (.and (.mem v y) (.mem y a)))) :=
  allE_at v _ D

def uni_intro (U a z y v Y : Nat) {Γ : List FOFormulaP}
    (D : NDP Ax Γ (.all z (.iff (.mem z U) (.ex y (.and (.mem z y) (.mem y a))))))
    (dv : NDP Ax Γ (.mem v Y)) (dY : NDP Ax Γ (.mem Y a))
    (hUz : U ≠ z := by omega) (haz : a ≠ z := by omega) (hyz : y ≠ z := by omega)
    (hvy : v ≠ y := by omega) (hay : a ≠ y := by omega) (_hYy : Y ≠ y := by omega) :
    NDP Ax Γ (.mem v U) :=
  .impE (NDP.iffER (uni_iff U a z y v D)) (exI_at Y (.and (.mem v Y) (.mem Y a)) (NDP.andI dv dY))

/-! ## Relativized Collection (Scott's trick) -/

/-- `a` is a least stage containing a `ψ`-witness `w`. -/
abbrev lsWitF (K w : Nat) (ψ : FOFormulaP) (a t : Nat) : FOFormulaP :=
  .and (fStgP K a) (.and (.ex w (.and (.mem w a) ψ))
    (.all t (.imp (fStgP K t) (.imp (.mem t a) (.not (.ex w (.and (.mem w t) ψ)))))))

def coll_core (kB : BasicSetsKitP) (K X W p w : Nat) (ψ : FOFormulaP)
    (hX : X < K) (hW : W < K) (hp : p < K) (hw : w < K) (hψK : ψ.freshVar ≤ K)
    (hXW : X ≠ W) (hXp : X ≠ p) (hXw : X ≠ w) (hWp : W ≠ p) (hWw : W ≠ w) (hpw : p ≠ w)
    (hψW : ψ.usesVar W = false) (hψX : ψ.usesVar X = false) (hψp : ψ.hasBound p = false)
    (hψw : ψ.hasBound w = false) :
    NDP ZFAxP [] (.ex W (.and (fWFP K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w W) ψ))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v9 : ψ.usesVar (K + 14) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v10 : ψ.usesVar (K + 15) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v11 : ψ.usesVar (K + 16) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v12 : ψ.usesVar (K + 17) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormulaP.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormulaP.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormulaP.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormulaP.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormulaP.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormulaP.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormulaP.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormulaP.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormulaP.hasBound_eq_false_of_usesVar v8
  have c9 : ψ.hasBound (K + 14) = false := FOFormulaP.hasBound_eq_false_of_usesVar v9
  have c10 : ψ.hasBound (K + 15) = false := FOFormulaP.hasBound_eq_false_of_usesVar v10
  have c11 : ψ.hasBound (K + 16) = false := FOFormulaP.hasBound_eq_false_of_usesVar v11
  have c12 : ψ.hasBound (K + 17) = false := FOFormulaP.hasBound_eq_false_of_usesVar v12
  have cW : ψ.hasBound W = false := FOFormulaP.hasBound_eq_false_of_usesVar hψW
  have cX : ψ.hasBound X = false := FOFormulaP.hasBound_eq_false_of_usesVar hψX
  -- `b := {least stage with a ψ(p, ·)-witness : p ∈ X}` (`b = K+5`, `s = K+7`, `t = K+8`)
  refine exE_self (NDP.weakenNil (ls_coll_core kB K (K + 9) X (K + 5) p (K + 7) (K + 8)
    (.ex w (.and (.mem w (K + 7)) ψ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [FOFormulaP.freshVar, FOFormulaP.not, FOFormulaP.and, FOFormulaP.ex]; omega)
      (by fo_simpP) (by fo_simpP) (by fo_simpP)
    (by fo_simpP))) ?_
  -- `W₀ := ⋃ b` (`K+9`)
  refine exE_self (kB.union _ (K + 5) (K + 9) (K + 10) (K + 11) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine exI_at (K + 9) (.and (fWFP K (K + 9)) (.all p (.imp (.mem p X)
    (.imp (.ex w (.and (fWFP K w) ψ)) (.ex w (.and (.mem w (K + 9)) ψ)))))) (NDP.andI ?_ ?_)
  · -- `WF(W₀)`
    refine wfset kB K (K + 9) (K + 12) (allI_self (.impI ?_))
    refine exE_at (K + 13) (.and (.mem (K + 12) (K + 13)) (.mem (K + 13) (K + 5)))
      (.impE (NDP.iffEL (uni_iff (K + 9) (K + 5) (K + 10) (K + 11) (K + 12) (by nhypP)))
        NDP.hyp0) ?_
    refine exE_at (K + 14) (.and (.mem (K + 14) X)
        (lsWitF K w (ψ.subst p (K + 14)) (K + 13) (K + 8)))
      (.impE (NDP.iffEL (allE_at (K + 13) (.iff (.mem (K + 13) (K + 5)) (.ex p (.and (.mem p X)
          (lsWitF K w ψ (K + 13) (K + 8)))))
        (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
          (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhypP)))
        (NDP.andER (φ := .mem (K + 12) (K + 13)) (by nhypP))) ?_
    refine stg_elim K (K + 13) (K + 15) (by apply NDP.andEL; focus (apply NDP.andER; nhypP)) ?_
    exact wf_intro K (K + 15) (K + 13) (K +
      12) (by apply NDP.andEL; nhypP) (by apply NDP.andER; nhypP)
      (by apply NDP.andEL; nhypP)
  · -- the collection property, with eigenvariable `p₀ = K+12`
    refine allI_at (K + 12) (.imp (.mem (K + 12) X)
      (.imp (.ex w (.and (fWFP K w) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 9)) (ψ.subst p (K + 12)))))) (.impI (.impI ?_))
    refine exE_at (K + 13) (.and (fWFP K (K + 13)) ((ψ.subst p (K + 12)).subst w (K + 13)))
      NDP.hyp0 ?_
    refine wf_elim K (K + 13) (K + 14) (K + 15) (NDP.andEL NDP.hyp0) ?_
    refine exE_at (K + 16) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8))
      (ls_exists kB K (K + 7) (K + 8) (K + 15) (.ex w (.and (.mem w (K + 7)) (ψ.subst p (K + 12))))
        (.ex w (.and (.mem w (K + 15)) (ψ.subst p (K + 12))))
        (stg_intro K (K + 14) (K + 15) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP))
        (exI_at (K + 13) (.and (.mem (K + 13) (K + 15)) ((ψ.subst p (K + 12)).subst w (K + 13)))
          (NDP.andI (by apply NDP.andER; nhypP) (NDP.andER (φ := fWFP K (K + 13)) (by nhypP))))) ?_
    refine exE_at (K + 17) (.and (.mem (K + 17) (K + 16)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (NDP.andEL (NDP.andER NDP.hyp0)) ?_
    refine exI_at (K + 17) (.and (.mem (K + 17) (K + 9)) ((ψ.subst p (K + 12)).subst w (K + 17)))
      (NDP.andI ?_ (NDP.andER NDP.hyp0))
    refine uni_intro (K + 9) (K + 5) (K + 10) (K + 11) (K + 17) (K + 16) (by nhypP)
      (NDP.andEL NDP.hyp0) ?_
    exact .impE (NDP.iffER (allE_at (K + 16) (.iff (.mem (K + 16) (K + 5)) (.ex p (.and (.mem p X)
        (lsWitF K w ψ (K + 16) (K + 8)))))
      (x := K + 7) (φ := .iff (.mem (K + 7) (K + 5)) (.ex p (.and (.mem p X)
        (lsAt K (.ex w (.and (.mem w (K + 7)) ψ)) (K + 7) (K + 8) (K + 7))))) (by nhypP)))
      (exI_at (K + 12) (.and (.mem (K + 12) X) (lsWitF K w (ψ.subst p (K + 12)) (K + 16) (K + 8)))
        (NDP.andI (by nhypP) (by nhypP)))

/-! ## Minimal witnesses -/

/-- `a` is a least stage containing a witness `v` of `ψ[w := v]`. -/
abbrev lsWit2F (K w v : Nat) (ψ : FOFormulaP) (a t : Nat) : FOFormulaP :=
  .and (fStgP K a) (.and (.ex v (.and (.mem v a) (ψ.subst w v)))
    (.all t (.imp (fStgP K t) (.imp (.mem t a) (.not (.ex v (.and (.mem v t) (ψ.subst w v))))))))

def minwit_core (kB : BasicSetsKitP) (K w v H S : Nat) (ψ : FOFormulaP)
    (hw : w < K) (hv : v < K) (hH : H < K) (hS : S < K) (hψK : ψ.freshVar ≤ K)
    (hwv : w ≠ v) (hwH : w ≠ H) (hwS : w ≠ S) (hvH : v ≠ H) (hvS : v ≠ S) (hHS : H ≠ S)
    (hψv : ψ.usesVar v = false) (hψH : ψ.usesVar H = false) (hψS : ψ.usesVar S = false)
    (hψw : ψ.hasBound w = false) :
    NDP ZFAxP [] (.imp (.ex w (.and (fWFP K w) ψ))
      (.ex w (.and (fWFP K w) (.and ψ
        (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S)))))))))) := by
  have v0 : ψ.usesVar (K + 5) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v1 : ψ.usesVar (K + 6) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v2 : ψ.usesVar (K + 7) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v3 : ψ.usesVar (K + 8) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v4 : ψ.usesVar (K + 9) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v5 : ψ.usesVar (K + 10) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v6 : ψ.usesVar (K + 11) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v7 : ψ.usesVar (K + 12) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have v8 : ψ.usesVar (K + 13) = false := FOFormulaP.usesVar_of_ge_freshVar ψ (by omega)
  have c0 : ψ.hasBound (K + 5) = false := FOFormulaP.hasBound_eq_false_of_usesVar v0
  have c1 : ψ.hasBound (K + 6) = false := FOFormulaP.hasBound_eq_false_of_usesVar v1
  have c2 : ψ.hasBound (K + 7) = false := FOFormulaP.hasBound_eq_false_of_usesVar v2
  have c3 : ψ.hasBound (K + 8) = false := FOFormulaP.hasBound_eq_false_of_usesVar v3
  have c4 : ψ.hasBound (K + 9) = false := FOFormulaP.hasBound_eq_false_of_usesVar v4
  have c5 : ψ.hasBound (K + 10) = false := FOFormulaP.hasBound_eq_false_of_usesVar v5
  have c6 : ψ.hasBound (K + 11) = false := FOFormulaP.hasBound_eq_false_of_usesVar v6
  have c7 : ψ.hasBound (K + 12) = false := FOFormulaP.hasBound_eq_false_of_usesVar v7
  have c8 : ψ.hasBound (K + 13) = false := FOFormulaP.hasBound_eq_false_of_usesVar v8
  have cv : ψ.hasBound v = false := FOFormulaP.hasBound_eq_false_of_usesVar hψv
  have cH : ψ.hasBound H = false := FOFormulaP.hasBound_eq_false_of_usesVar hψH
  have cS : ψ.hasBound S = false := FOFormulaP.hasBound_eq_false_of_usesVar hψS
  refine .impI ?_
  -- w₀ = K+5, h₀ = K+6, S₀ = K+9 (s = K+7, t = K+8 are binder names)
  refine exE_at (K + 5) (.and (fWFP K (K + 5)) (ψ.subst w (K + 5))) NDP.hyp0 ?_
  refine wf_elim K (K + 5) (K + 6) (K + 9) (NDP.andEL NDP.hyp0) ?_
  refine exE_at (K + 10) (lsWit2F K w v ψ (K + 10) (K + 8))
    (ls_exists kB K (K + 7) (K + 8) (K + 9) (.ex v (.and (.mem v (K + 7)) (ψ.subst w v)))
      (.ex v (.and (.mem v (K + 9)) (ψ.subst w v)))
      (stg_intro K (K + 6) (K + 9) (by apply NDP.andEL; nhypP) (by apply NDP.andEL; nhypP))
      (exI_at (K + 5) (.and (.mem (K + 5) (K + 9)) (ψ.subst w (K + 5)))
        (NDP.andI (by apply NDP.andER; nhypP) (NDP.andER (φ := fWFP K (K + 5)) (by nhypP))))) ?_
  refine exE_at (K + 11) (.and (.mem (K + 11) (K + 10)) (ψ.subst w (K + 11)))
    (NDP.andEL (NDP.andER NDP.hyp0)) ?_
  refine exI_at (K + 11) (.and (fWFP K (K + 11)) (.and (ψ.subst w (K + 11))
    (.all H (.imp (fIsHierP K H) (.all S (.imp (.mem S H)
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))))))
    (NDP.andI ?_ (NDP.andI (NDP.andER NDP.hyp0) ?_))
  · refine stg_elim K (K + 10) (K + 12) (by apply NDP.andEL; nhypP) ?_
    exact wf_intro K (K + 12) (K + 10) (K +
      11) (by apply NDP.andEL; nhypP) (by apply NDP.andER; nhypP)
      (by apply NDP.andEL; nhypP)
  · refine allI_at (K + 12) (.imp (fIsHierP K (K + 12)) (.all S (.imp (.mem S (K + 12))
      (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem (K + 11) S))))) (.impI ?_)
    refine allI_at (K + 13) (.imp (.mem (K + 13) (K + 12))
      (.imp (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))) (.mem (K + 11) (K + 13))))
      (.impI (.impI ?_))
    refine NDP.cut (φ := fIsHierP (K + 1) (K + 12)) (hier_shift K (K + 1) (K + 12) (by nhypP)) ?_
    refine NDP.orE (stg_tri kB K (K + 10) (K + 13) (by apply NDP.andEL; nhypP)
      (stg_intro K (K + 12) (K + 13) (by nhypP) (by nhypP))) ?_ (NDP.orE NDP.hyp0 ?_ ?_)
    · exact hier_t3 kB (K + 1) (K + 12) (K + 13) (K + 10) (K + 11) (by nhypP) (by nhypP) (by nhypP)
        (by apply NDP.andEL; nhypP)
    · exact NDP.eqMemRE NDP.hyp0 (by apply NDP.andEL; nhypP)
    · refine NDP.efqE (NDP.notE (.impE (.impE (allE_at (K + 13) (.imp (fStgP K (K + 13))
        (.imp (.mem (K + 13) (K + 10)) (.not (.ex v (.and (.mem v (K + 13)) (ψ.subst w v))))))
        (x := K + 8) (φ := .imp (fStgP K (K + 8)) (.imp (.mem (K + 8) (K + 10))
          (.not (.ex v (.and (.mem v (K + 8)) (ψ.subst w v))))))
        (by apply NDP.andER; focus (apply NDP.andER; nhypP)))
        (stg_intro K (K + 12) (K + 13) (by nhypP) (by nhypP))) (by nhypP)) (by nhypP))

end ZFStagesP

end OpenTuring.Theory.ZF.ORear.Internal.Hull
