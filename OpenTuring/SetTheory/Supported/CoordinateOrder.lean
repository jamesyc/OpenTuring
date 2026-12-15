module
public import OpenTuring.SetTheory.Supported.CoordinateTuples

/-! Every coordinate vertex is earlier than the label carrying its
source tuple.  This is the actual well-founded dependency calculation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Pool.label_slot_before (order : DefinableGlobalWellOrder V) (r s p t : V) :
    order.relation s (Pool.labelCode r s p t) :=
  order.trans (order.first_before_pair s (⟨p, t⟩ₖ : V))
    (order.trans (order.second_before_pair r (⟨s, ⟨p, t⟩ₖ⟩ₖ : V))
      (order.second_before_pair 1 (⟨r, ⟨s, ⟨p, t⟩ₖ⟩ₖ⟩ₖ : V)))

theorem Pool.slot_tuple_before (order : DefinableGlobalWellOrder V) {label code tuple : V}
    (formed : Pool.IsLabel label) (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V)) :
    order.relation tuple label := by
  obtain ⟨r, s, p, t, rfl⟩ := formed
  rw [Pool.slot_code] at slot
  rw [slot]
  exact order.trans (order.second_before_pair code tuple)
    (Pool.label_slot_before order r (⟨code, tuple⟩ₖ : V) p t)

theorem TokenTuple.vertex_before (order : DefinableGlobalWellOrder V) {pool level tuple i : V}
    (formed : TokenTuple pool level tuple) (inside : i ∈ lh tuple) :
    order.relation (tokenVertex (znth tuple i)) tuple := by
  have token := formed.entry inside
  have first := order.first_before_pair (tokenVertex (znth tuple i)) (tokenPath (znth tuple i))
  rw [← token.1] at first
  exact order.trans first
    (order.trans (order.second_before_pair i (znth tuple i))
      (order.membership (formed.sequence.znth inside)))

theorem coordinate_vertices_before {order : DefinableGlobalWellOrder V}
    {pool gamma alpha parent tuple label code child : V}
    (closed : ClosedPool order pool) (index : alpha ∈ pool) (formed : TokenTuple pool gamma tuple)
    (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) (labelFormed : Pool.IsLabel label)
    (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V))
    (member : child ∈ range (coordinateTuple pool gamma (pathTail parent) tuple)) :
    order.relation (tokenVertex child) label := by
  obtain ⟨typed, length, reads⟩ := coordinateTuple_spec closed index formed high nonempty below
  obtain ⟨i, edge⟩ := mem_range_iff.mp member
  have available : i ∈ lh tuple := length ▸ typed.sequence.lt_lh_of_mem edge
  have childEq : child = mergeToken (pathTail parent) (znth tuple i) :=
    (typed.sequence.znth_eq_of_mem edge).symm.trans (reads i available)
  rw [childEq, mergeToken_vertex]
  exact order.trans (formed.vertex_before order available) (Pool.slot_tuple_before order labelFormed slot)

end OpenTuring.SetTheory.Supported
