module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.WitnessFormula

import OpenTuring.Theory.ZF.ORear.Internal.Hull.WitnessClosure
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Internal.Hull.Stages

/-!
# Hull G-module II: minimal-witness sets, totality, functionality, invariant
(`OpenTuring.Theory.ZF.ORear.Hull.MinimalWitnesses`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit liftStagesKit)

namespace GH

open H

variable {K : Nat} {ψ : FOFormula} {d h : Nat}

/-- G3: the step relation is functional (extensionality). -/
theorem phiFunc (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.all (K + 90) (.all (K + 91) (.all (K + 92) (.imp (fPhiG K ψ d h (K + 90) (K + 91))
      (.imp (fPhiG K ψ d h (K + 90) (K + 92)) (.eq (K + 91) (K + 92))))))) := by
  apply NDP.retract
  simp only [fPhiG, fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.phiFunc (liftBasicSetsKit kB) hψ.toSchema (Γ.map toFormulaP))

/-- The set of all minimal witnesses for `p` exists. -/
theorem Mset (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (p m : Nat)
    (hp : p < K + 1 ∨ (K + 6 ≤ p ∧ p < K + 60)) (hm : K + 6 ≤ m)
    (hm60 : m < K + 60 ∨ K + 65 ≤ m) (hmp : m ≠ p) :
    ND ZFAx Γ (.ex m (.all (K + 4) (.iff (.mem (K + 4) m) (fMinW K ψ d h (K + 4) p)))) := by
  apply NDP.retract
  simp only [fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.Mset (liftBasicSetsKit kB) hψ.toSchema (Γ.map toFormulaP) p m hp hm hm60
    hmp)

/-- G5a: the seed set exists. -/
theorem seedEx (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.imp (fWF (K + 60) h) (.ex (K + 8) (fSeedG K ψ d h (K + 8)))) := by
  apply NDP.retract
  simp only [fSeedG, fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.seedEx (liftBasicSetsKit kB) hψ.toSchema (Γ.map toFormulaP))

/-- G5b: the seed set satisfies the invariant. -/
theorem seedInv (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.imp (fWF (K + 60) h) (.imp (fSeedG K ψ d h (K + 8)) (fPinvG K ψ d h (K + 8)))) := by
  apply NDP.retract
  simp only [fSeedG, fPinvG, fMinW, psi2, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.seedInv (liftStagesKit basicSetsKit kS) hψ.toSchema (Γ.map toFormulaP))

/-- G6: the step relation preserves the invariant. -/
theorem presInv (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) :
    ND ZFAx Γ (.all (K + 90) (.all (K + 91) (.imp (fPinvG K ψ d h (K + 90))
      (.imp (fPhiG K ψ d h (K + 90) (K + 91)) (fPinvG K ψ d h (K + 91)))))) := by
  apply NDP.retract
  simp only [fPhiG, fPinvG, fMinW, psi2, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.presInv (liftStagesKit basicSetsKit kS) hψ.toSchema (Γ.map toFormulaP))

/-- G7: minimal witnesses exist (via `MinWitStmt` at base `K + 61`). -/
theorem minWEx (kS : StagesKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (p : Nat) (hp : p < K) :
    ND ZFAx Γ (.imp (.ex (K + 4) (.and (fWF (K + 60) (K + 4)) (psi2 ψ d h (K + 4) p)))
      (.ex (K + 4) (fMinW K ψ d h (K + 4) p))) := by
  apply NDP.retract
  simp only [fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.minWEx (liftStagesKit basicSetsKit kS) hψ.toSchema (Γ.map toFormulaP) p
    hp)

/-- G4 auxiliary: for a fixed `u = K+5`, `⋃_{p ⊆ u} MinW(·, p)` exists. -/
theorem tuLemma (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) :
    ND ZFAx [] (.ex (K + 12) (.all (K + 4) (.iff (.mem (K + 4) (K + 12))
      (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))  := by
  apply NDP.retract
  simp only [fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.tuLemma (liftBasicSetsKit kB) hψ.toSchema)

theorem tuAllLemma (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Y : Nat) (_hY : K + 70 ≤ Y) :
    ND ZFAx [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6))))))))) := by
  apply NDP.retract
  simp only [fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.tuAllLemma (liftBasicSetsKit kB) hψ.toSchema Y _hY)

theorem phiTotalAux (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y')
    (tuAll : ND ZFAx [] (.all (K + 5) (.imp (.mem (K + 5) Y) (.ex (K + 12) (.all (K + 4)
      (.iff (.mem (K + 4) (K + 12))
        (.ex (K + 6) (.and (fSub (K + 60) (K + 6) (K + 5)) (fMinW K ψ d h (K + 4) (K + 6)))))))))) :
    ND ZFAx Γ (.ex Y' (fPhiG K ψ d h Y Y')) := by
  apply NDP.retract
  simp only [fPhiG, fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.phiTotalAux (liftBasicSetsKit kB) hψ.toSchema (Γ.map toFormulaP) Y Y' hY
    hY' hne
    (by
      have h := NDP.ofPure (Ax := Internal.Hull.ZFAxP) (fun _ => Internal.Hull.ZFAxP.ofPure) tuAll
      simp only [fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
        ← Internal.Hull.toFormulaP_subst] at h
      exact h))

/-- G4: the step relation is total. -/
theorem phiTotal (kB : BasicSetsKit) (hψ : PsiOK K ψ d h) (Γ : List FOFormula) (Y Y' : Nat)
    (hY : K + 70 ≤ Y) (hY' : K + 70 ≤ Y') (hne : Y ≠ Y') :
    ND ZFAx Γ (.ex Y' (fPhiG K ψ d h Y Y')) := by
  apply NDP.retract
  simp only [fPhiG, fMinW, psi2, Internal.Hull.toFormulaP_all, Internal.Hull.toFormulaP_imp,
    ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.GH.phiTotal (liftBasicSetsKit kB) hψ.toSchema (Γ.map toFormulaP) Y Y' hY
    hY' hne)

end GH

end OpenTuring.Theory.ZF.ORear
