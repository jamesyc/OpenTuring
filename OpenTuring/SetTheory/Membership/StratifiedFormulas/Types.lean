module
public import OpenTuring.Logic.Stratification
public import OpenTuring.SetTheory.Membership.GraphFormulas

/-! Type assignments for stratified graph formulas, independent of
extensionality and comprehension. Shared by NF and NFU. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

/-- The ordinary pair formula raises the common type of its two arguments once. -/
theorem stratifiedAt_pair {n : Nat} (types : Nat → Int) (a b p : Fin n)
    (same : types a = types b) (result : types p = types a + 1) :
    StratifiedAt types (ScopedFormula.pair a b p).formula := by
  refine ⟨types a, ?_⟩
  simp [ScopedFormula.iff, ScopedFormula.both, ScopedFormula.implies,
    ScopedFormula.either, ScopedFormula.memAt, ScopedFormula.eqAt,
    StratifiedAt, pushValue, same, result]

/-- A Kuratowski pair raises the common argument type twice. -/
theorem stratifiedAt_orderedPair {n : Nat} (types : Nat → Int) (a b p : Fin n)
    (same : types a = types b) (result : types p = types a + 2) :
    StratifiedAt types (ScopedFormula.orderedPair a b p).formula := by
  refine ⟨types a + 1, types a + 1, ?_, ?_, ?_⟩
  · apply stratifiedAt_pair <;> simp [pushValue]
  · apply stratifiedAt_pair <;> simp [pushValue, same]
  · apply stratifiedAt_pair <;> simp [pushValue, result, Int.add_assoc]

/-- Lookup in a Kuratowski graph is homogeneous in input and output. -/
theorem stratifiedAt_graphAt {n : Nat} (types : Nat → Int) (graph x y : Fin n)
    (same : types x = types y) (result : types graph = types x + 3) :
    StratifiedAt types (ScopedFormula.graphAt graph x y).formula := by
  refine ⟨types x + 2, ?_, ?_⟩
  · change types x + 2 + 1 = types graph
    omega
  · apply stratifiedAt_orderedPair <;> simp [pushValue, same]

end OpenTuring.Theory.NF
