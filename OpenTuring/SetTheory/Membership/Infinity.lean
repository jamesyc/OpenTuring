module
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Infinity expressed by an adjunction-closed family. The base clause
includes every memberless object, so it is meaningful with urelements. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u}

def AdjunctionInfinity (E : V → V → Prop) : Prop :=
  ∃ family,
    (∀ empty, Empty E empty → E empty family) ∧
    (∀ a x result, E a family → Adjoin E a x result → E result family) ∧
    (∀ universalSet, (∀ x, E x universalSet) → ¬E universalSet family)

end OpenTuring.SetTheory.Membership
