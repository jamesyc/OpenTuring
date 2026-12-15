module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Stages.WellFounded
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.StageCollection

/-!
# Relativized Collection and minimal witnesses (`OpenTuring.Theory.ZF.ORear.Stages.Collection`)

Relativized Collection (Scott's trick) and minimal-rank witnesses over well-founded stages.
-/


@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear


namespace ZFStages

open Internal.Hull

variable {Ax : FOFormula → Prop}

/-! ## Relativized Collection (Scott's trick) -/

/-- `a` is a least stage containing a `ψ`-witness `w`. -/
abbrev lsWitF (K w : Nat) (ψ : FOFormula) (a t : Nat) : FOFormula :=
  .and (fStg K a) (.and (.ex w (.and (.mem w a) ψ))
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (.ex w (.and (.mem w t) ψ)))))))

theorem coll_core (kB : BasicSetsKit) (K X W p w : Nat) (ψ : FOFormula)
    (hX : X < K) (hW : W < K) (hp : p < K) (hw : w < K) (hψK : ψ.freshVar ≤ K)
    (hXW : X ≠ W) (hXp : X ≠ p) (hXw : X ≠ w) (hWp : W ≠ p) (hWw : W ≠ w) (hpw : p ≠ w)
    (hψW : ψ.usesVar W = false) (hψX : ψ.usesVar X = false) (hψp : ψ.hasBound p = false)
    (hψw : ψ.hasBound w = false) :
    ND ZFAx [] (.ex W (.and (fWF K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWF K w) ψ)) (.ex w (.and (.mem w W) ψ))))))) := by
  apply NDP.retract
  exact ZFStagesP.coll_core (liftBasicSetsKit kB) K X W p w (toFormulaP ψ) hX hW hp hw
    (by simpa using hψK) hXW hXp hXw hWp hWw hpw (by simpa using hψW)
    (by simpa using hψX) (by simpa using hψp) (by simpa using hψw)

/-! ## Minimal witnesses -/

/-- `a` is a least stage containing a witness `v` of `ψ[w := v]`. -/
abbrev lsWit2F (K w v : Nat) (ψ : FOFormula) (a t : Nat) : FOFormula :=
  .and (fStg K a) (.and (.ex v (.and (.mem v a) (ψ.subst w v)))
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (.ex v (.and (.mem v t) (ψ.subst w v))))))))

theorem minwit_core (kB : BasicSetsKit) (K w v H S : Nat) (ψ : FOFormula)
    (hw : w < K) (hv : v < K) (hH : H < K) (hS : S < K) (hψK : ψ.freshVar ≤ K)
    (hwv : w ≠ v) (hwH : w ≠ H) (hwS : w ≠ S) (hvH : v ≠ H) (hvS : v ≠ S) (hHS : H ≠ S)
    (hψv : ψ.usesVar v = false) (hψH : ψ.usesVar H = false) (hψS : ψ.usesVar S = false)
    (hψw : ψ.hasBound w = false) :
    ND ZFAx [] (.imp (.ex w (.and (fWF K w) ψ))
      (.ex w (.and (fWF K w) (.and ψ
        (.all H (.imp (fIsHier K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S)))))))))) := by
  apply NDP.retract
  have d := ZFStagesP.minwit_core (liftBasicSetsKit kB) K w v H S (toFormulaP ψ) hw hv hH hS
    (by simpa using hψK) hwv hwH hwS hvH hvS hHS (by simpa using hψv)
    (by simpa using hψH) (by simpa using hψS) (by simpa using hψw)
  rw [toFormulaP_subst] at d
  exact d

end ZFStages

end OpenTuring.Theory.ZF.ORear
