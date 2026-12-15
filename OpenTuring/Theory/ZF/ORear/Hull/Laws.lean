module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Orbits
public import OpenTuring.Theory.ZF.ORear.Hull.MinimalWitnesses
public import OpenTuring.Theory.ZF.ORear.Hull.Transport

import OpenTuring.Theory.ZF.ORear.Hull.Schema.WitnessHull
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Internal.Hull.Stages

/-!
# The `WF`-relativized `G_B2` hull (`OpenTuring.Theory.ZF.ORear.Hull.Laws`)

`theorem hullWF (kB : BasicSetsKit) (kS : StagesKit) : HullWFStmt`.

Construction (base `K`, `W = K+60`, recursion base `B = K+70`): Zermelo naturals `N = K+9`,
`e = K+7 = ∅`, seed `c = K+8 = {minimal ψ(·,h)-witnesses}`, canonical step
`Φ(Y, Y') :⇔ Y' = Y ∪ {minimal ψ(·,p)-witnesses : p ⊆ u ∈ Y}`, orbit `Q = K+104` (by recursion on
`N`), hull `C = ⋃ Q`; finally transport `fWF (K+60) ↦ fWF K`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit liftStagesKit)

namespace HF

open H GH

variable {K : Nat} {ψ : FOFormula} {d h : Nat}

theorem psi2_usesVar_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2 ψ d h a b).usesVar v = false :=
  FOFormula.usesVar_subst_ne hb _ (FOFormula.usesVar_subst_ne ha _ hψv)

theorem psi2_hasFree_small {a b v : Nat} (hψv : ψ.usesVar v = false) (ha : v ≠ a) (hb : v ≠ b) :
    (psi2 ψ d h a b).hasFree v = false :=
  FOFormula.hasFree_eq_false_of_usesVar (psi2_usesVar_small hψv ha hb)

theorem psi2_sub1_small {a b y : Nat} (ha : ψ.usesVar a = false) (hah : h ≠ a) (hba : b ≠ a)
    (hyh : y ≠ h) : (psi2 ψ d h a b).subst a y = psi2 ψ d h y b := by
  unfold psi2
  rw [GH.subst_comm hah hba hyh, GH.subst_chain ψ ha]

theorem psi_hasFree_ge (hψ : PsiOK K ψ d h) {v : Nat} (hv : K ≤ v) : ψ.hasFree v = false :=
  FOFormula.hasFree_eq_false_of_usesVar (psi_usesVar hψ hv)

/-- `C = ⋃ Q` gives `WF(C)` from the invariant. -/
theorem hullWFPart (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (C : Nat)
    (hC : C < K) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
        (fWF (K+60) C))) := by
  apply NDP.retract
  simp only [fPinvG, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.HF.hullWFPart (liftStagesKit basicSetsKit kS) hψ.toSchema
    (Γ.map toFormulaP) C hC)

/-- Seed clause. -/
theorem hullSeedPart (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (C w : Nat)
    (hC : C < K) (hw : w < K) (hCw : C ≠ w) (_hwd : w ≠ d) (_hwh : w ≠ h)
    (hψw : ψ.usesVar w = false) (_hψC : ψ.usesVar C = false) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
      (.imp (.mem (K+8) (K+104)) (.imp (fSeedG K ψ d h (K+8)) (hullSeed (K+60) ψ d C w)))) := by
  apply NDP.retract
  simp only [fSeedG, fMinW, psi2, hullSeed, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.HF.hullSeedPart (liftStagesKit basicSetsKit kS) hψ.toSchema
    (Γ.map toFormulaP) C w hC hw hCw _hwd _hwh (by simpa using hψw) (by simpa using _hψC))

/-- Closure clause. -/
theorem hullClosPart (kB : BasicSetsKit) (kS : StagesKit) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormula) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (_hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    ND ZFAx Γ (.imp (.all (K+105) (.iff (.mem (K+105) C)
        (.ex (K+106) (.and (.mem (K+105) (K+106)) (.mem (K+106) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104))
        (.all (K+108) (.imp (fPhiG K ψ d h (K+107) (K+108)) (.mem (K+108) (K+104))))))
          (.imp (.all (K+107) (.imp (.mem (K+107) (K+104)) (fPinvG K ψ d h (K+107))))
      (hullClos (K+60) ψ d h C u p w)))) := by
  apply NDP.retract
  simp only [fPhiG, fPinvG, fMinW, psi2, hullClos, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.HF.hullClosPart (liftBasicSetsKit kB) (liftStagesKit kB kS) hψ.toSchema
    (Γ.map toFormulaP) C u p w hC hu hp hw hCu hCp hCw hup huw hpw hud huh hpd hph hwd hwh
    (by simpa using _hψC) (by simpa using hψu) (by simpa using hψp) (by simpa using hψw))

/-- The hull at base `K + 60`. -/
theorem hullCore (kB : BasicSetsKit) (kS : StagesKit) (hψ : PsiOK K ψ d h)
    (Γ : List FOFormula) (C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (_hCd : C ≠ d) (hCh : C ≠ h)
    (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w)
    (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψC : ψ.usesVar C = false) (hψu : ψ.usesVar u = false) (hψp : ψ.usesVar p = false)
    (hψw : ψ.usesVar w = false) :
    ND ZFAx Γ (.imp (fWF (K+60) h) (.ex C (.and (fWF (K+60) C)
      (.and (hullClos (K+60) ψ d h C u p w) (hullSeed (K+60) ψ d C w))))) := by
  apply NDP.retract
  simp only [psi2, hullClos, hullSeed, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.HF.hullCore (liftBasicSetsKit kB) (liftStagesKit kB kS) hψ.toSchema
    (Γ.map toFormulaP) C u p w hC hu hp hw _hCd hCh hCu hCp hCw hup huw hpw hud huh hpd hph hwd
    hwh (by simpa using hψC) (by simpa using hψu) (by simpa using hψp) (by simpa using hψw))

end HF

/-- **The `WF`-relativized `G_B2` hull exists** (Foundation-free ZF, constructive meta-theory). -/
theorem hullWF (kB : BasicSetsKit) (kS : StagesKit) : HullWFStmt := by
  intro Γ K ψ d h C u p w hfr hd hh hC hu hp hw hdh hCd hCh hCu hCp hCw hup huw hpw hud huh hpd
    hph hwd hwh hψC hψu hψp hψw hbd hbh hWF
  -- Specialize the arbitrary formula, not the compiled predicate placeholder.
  apply NDP.retract
  simp only [hullClos, hullSeed, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact Internal.Hull.hullWF (liftBasicSetsKit kB) (liftStagesKit kB kS)
    (Γ.map toFormulaP) K (toFormulaP ψ) d h C u p w (by simpa using hfr)
    hd hh hC hu hp hw hdh hCd hCh hCu hCp hCw hup huw hpw hud huh hpd hph hwd hwh
    (by simpa using hψC) (by simpa using hψu) (by simpa using hψp) (by simpa using hψw)
    (by simpa using hbd) (by simpa using hbh)
    (NDP.ofPure (fun _ => Internal.Hull.ZFAxP.ofPure) hWF)

end OpenTuring.Theory.ZF.ORear
