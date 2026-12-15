module
import OpenTuring.Theory.ZF.ORear.Hull.Schema.WitnessHull

/-! The schematic proof must be usable independently of any concrete kits or
arithmetic witness. -/
set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Hull.Stages
  OpenTuring.Theory.ZF.ORear.Stages.Laws OpenTuring.Theory.ZF.ORear.Internal.Hull.WitnessHull
  OpenTuring.Theory.ZF.ORear.BasicSets.Collection OpenTuring.Theory.ZF.ORear.Internal.LiftDeduction

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open OpenTuring.Theory.ZF.ORear.Internal.Hull

example (kB : BasicSetsKitP) (kS : StagesKitP) : HullWFStmtP := hullWF kB kS

-- Different predicate indices and arities must work, not just the fixed hull witness.
example (kB : BasicSetsKitP) (Γ : List FOFormulaP) (p : Nat) :
    let R := FOFormulaP.pred p [2, 3, 7]
    NDP ZFAxP Γ (.imp (.all 2 (.imp (.mem 2 0) (.ex 4 (.all 3 (.iff (.mem 3 4) R)))))
      (.ex 1 (.all 3 (.iff (.mem 3 1) (.ex 2 (.and (.mem 2 0) R)))))) :=
  H.iunion kB Γ 0 1 2 3 4 (.pred p [2, 3, 7]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl
