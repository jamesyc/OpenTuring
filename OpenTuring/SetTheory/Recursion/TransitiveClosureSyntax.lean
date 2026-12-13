module
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-! Syntax for transitive closure via finite union iteration. The blueprint and
formula are adapted from `Vendor/Foundation/FirstOrder/SetTheory/TransitiveClosure.lean`
(`itersUnionBlueprint` and `transClosure.dfn`), under Apache License 2.0; see
`Vendor/FOUNDATION_LICENSE`. The relative-constructible stage semantics checks
the formula's definitional identity against the pinned Foundation construction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def iteratedUnionBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y z i x. !sUnion.dfn y z”

/-- Membership in the union of all finite union-iterates of the input set. -/
def transitiveClosureDef : SetTheorySemisentence 2 :=
  f“y x. ∀ z, z ∈ y ↔ ∃ n, (n ∈ !isω ∧ z ∈ !iteratedUnionBlueprint.resultDef n x)”

end OpenTuring.SetTheory.Recursion
