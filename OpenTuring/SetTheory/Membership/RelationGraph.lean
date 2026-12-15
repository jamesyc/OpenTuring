module
public import OpenTuring.SetTheory.Membership.Context

/-! Exact internal graphs of binary relations, using the shared Kuratowski
pair convention. Functionality and totality are separate proof obligations. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E R : V → V → Prop}

def RelationGraph (E R : V → V → Prop) (graph : V) : Prop :=
  ∀ p, E p graph ↔ ∃ x y, R x y ∧ OrderedPair E x y p

theorem RelationGraph.value (pairs : Pairing E) {graph x y : V}
    (spec : RelationGraph E R graph) : At E graph x y ↔ R x y := by
  constructor
  · rintro ⟨p, member, pair⟩
    obtain ⟨x', y', relation, pair'⟩ := (spec p).mp member
    obtain ⟨rfl, rfl⟩ := orderedPair_injective pair pair'
    exact relation
  · intro relation
    obtain ⟨p, pair⟩ := orderedPair_exists pairs x y
    exact ⟨p, (spec p).mpr ⟨x, y, relation, pair⟩, pair⟩

theorem RelationGraph.functionOn (pairs : Pairing E) {graph domain : V}
    (spec : RelationGraph E R graph)
    (total : ∀ x, E x domain → ∃ y, R x y)
    (unique : ∀ x y z, R x y → R x z → y = z)
    (bounded : ∀ x y, R x y → E x domain) : FunctionOn E graph domain := by
  constructor
  · intro x hx
    obtain ⟨y, relation⟩ := total x hx
    exact ⟨y, (spec.value pairs).mpr relation,
      fun z hz => unique x z y ((spec.value pairs).mp hz) relation⟩
  · intro p hp
    obtain ⟨x, y, relation, pair⟩ := (spec p).mp hp
    exact ⟨x, y, bounded x y relation, pair⟩

end OpenTuring.SetTheory.Membership
