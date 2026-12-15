module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Hull.RecursionInvariants

import OpenTuring.Theory.ZF.ORear.Internal.Hull.RecursionExistence
import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets

/-!
# Hull recursion III: the orbit set (`OpenTuring.Theory.ZF.ORear.Hull.Orbits`)

From Zermelo naturals `N ∋ e = ∅`, a functional `Φ` and an invariant `P` with `P(c)` preserved
by `Φ`, there is a set `Q ∋ c` closed under `Φ` all of whose members satisfy `P`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open Internal.Hull (NDP toFormulaP liftBasicSetsKit)

/-- Replacement relation: `n ∈ N ∧ ∃ g, Att(g) ∧ ⟨n, z⟩ ∈ g`. -/
def fRB (N n z e c B : Nat) (Φ : Nat → Nat → FOFormula) : FOFormula :=
  .and (.mem n N) (.ex (B + 17) (.and (fAttB (B + 17) e c B Φ) (fKPmB (B + 17) n z B)))

namespace H

theorem recMain (kB : BasicSetsKit) (Γ : List FOFormula) (B N e c : Nat) (hN : N < B)
    (he : e < B) (hc : c < B) (hNe : N ≠ e) (hNc : N ≠ c) (hec : e ≠ c)
    (Φ : Sch2 B (B + 40) e c) (P : Sch1 B (B + 40) e c) :
    ND ZFAx Γ (.imp (fNatB N e B) (.imp (fEmpty e (B + 39)) (.imp (fFuncB B Φ.f)
      (.imp (P.f c) (.imp (fPresB B Φ.f P.f) (fRecConclB c B Φ.f P.f)))))) :=
  NDP.retract (Internal.Hull.H.recMain (liftBasicSetsKit kB) (Γ.map toFormulaP) B N e c hN he hc
    hNe hNc hec Φ.toSchema P.toSchema)

end H

end OpenTuring.Theory.ZF.ORear
