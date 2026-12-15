module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.Basic

import OpenTuring.Theory.ZF.ORear.Internal.Hull.Transport
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
import OpenTuring.Theory.ZF.ORear.Internal.Hull.Stages

/-!
# Hull transport between `fWF` bases (`OpenTuring.Theory.ZF.ORear.Hull.Transport`)
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit liftStagesKit)

namespace H

theorem fSub_alpha (Γ : List FOFormula) (K W p u : Nat) (hp : p < K) (hu : u < K) (hKW : K < W) :
    ND ZFAx Γ (.iff (fSub W p u) (fSub K p u)) :=
  NDP.retract (Internal.Hull.H.fSub_alpha (Γ.map toFormulaP) K W p u hp hu hKW)

theorem hullTransport (kS : StagesKit) (Γ : List FOFormula) (K W : Nat) (hKW : K < W)
    (ψ : FOFormula) (d h C u p w : Nat) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K) :
    ND ZFAx Γ (.imp (.ex C (.and (fWF W C) (.and (hullClos W ψ d h C u p w) (hullSeed W ψ d C w))))
      (.ex C (.and (fWF K C) (.and (hullClos K ψ d h C u p w) (hullSeed K ψ d C w))))) := by
  apply NDP.retract
  simp only [hullClos, hullSeed, psi2, Internal.Hull.toFormulaP_all,
    Internal.Hull.toFormulaP_imp, ← Internal.Hull.toFormulaP_subst]
  exact (Internal.Hull.H.hullTransport (liftStagesKit basicSetsKit kS) (Γ.map toFormulaP) K W hKW
    (toFormulaP ψ) d h C u p w hC hu hp hw)

end H

end OpenTuring.Theory.ZF.ORear
