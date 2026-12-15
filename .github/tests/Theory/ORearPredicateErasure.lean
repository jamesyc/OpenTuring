module
import OpenTuring.Theory.ZF.ORear.Hull.Schema.Erasure

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Refutation
  OpenTuring.Theory.ZF.ORear.Stages.Laws OpenTuring.Theory.ZF.ORear.BasicSets.Collection

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear.Internal.Hull

-- A new predicate can disappear; its argument variables disappear with it.
example (x y : Nat) : (FOFormulaP.pred 0 [x, y] (by simp)).isPure = false := rfl
example (x y : Nat) : (FOFormulaP.pred 0 [x, y] (by simp)).erase = .bot := rfl

-- In a mixed formula only the schematic atom disappears. Both a binder and
-- a genuine free occurrence must survive the map.
example (x y z : Nat) :
    (FOFormulaP.all z (.imp (.pred 1 [x, y] (by simp)) (.mem x z))).erase =
      .all z (.imp .bot (.mem x z)) := rfl

example (Γ : List FOFormula) (ψ : FOFormula) (h : ND ZFAx Γ ψ) : ND ZFAx Γ ψ :=
  (NDP.ofPure (Ax := ZFAxP) (fun _ hψ => ZFAxP.ofPure hψ) h).retract

example (x y : Nat) : ND ZFAx [] (.imp (.eq x y) (.imp .bot .bot)) :=
  (NDP.eqPred (Ax := ZFAxP) (Γ := []) (p := 1) [x, x] 0 y (by simp) (by simp)).erase

-- The ordinary schema instance comes from inserting ψ before invoking Replacement.
example (Γ : List FOFormula) (ψ : FOFormula) : ND ZFAx Γ (foAxRep ψ) :=
  NDP.retract (.ax (ZFAxP.rep (toFormulaP ψ)))

example (ψ : FOFormulaP) : ND ZFAx [] (foAxRep ψ.erase) :=
  (NDP.ax (Γ := []) (ZFAxP.rep ψ)).erase
