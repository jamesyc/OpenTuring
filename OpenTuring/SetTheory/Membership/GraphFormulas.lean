module
public import OpenTuring.SetTheory.Membership.PairFormulas

/-! Scope-checked lookup in an internal graph of Kuratowski pairs. -/
@[expose] public section

namespace OpenTuring.Logic.Membership.ScopedFormula
open OpenTuring.SetTheory.Arithmetic

def graphAt {n : Nat} (graph x y : Fin n) : ScopedFormula n :=
  ex (both (memAt (0 : Fin _) graph.succ)
    (orderedPair x.succ y.succ (0 : Fin _)))

@[simp] theorem eval_formula_graphAt {V : Type u} {E : V → V → Prop} {s : Nat → V}
    (graph x y : Fin n) :
    Membership.eval E (graphAt graph x y).formula s ↔ At E (s graph) (s x) (s y) := by
  simp [graphAt, At, pushValue]

end OpenTuring.Logic.Membership.ScopedFormula
