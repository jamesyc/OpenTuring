module
public import OpenTuring.SetTheory.Graphs.TupleMapping
public import OpenTuring.SetTheory.Graphs.RelationImages

/-! Exact represented images of internally finite tuple ranges. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs.MapsTuple

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem target_member {graph source target y : V} (maps : MapsTuple graph source target)
    (member : y ∈ range target) : ∃ x ∈ range source, (⟨x, y⟩ₖ : V) ∈ graph := by
  obtain ⟨i, entry⟩ := mem_range_iff.mp member
  have index := maps.2.2.1.symm ▸ maps.2.1.lt_lh_of_mem entry
  have edge := maps.2.2.2 i index
  rw [maps.2.1.znth_eq_of_mem entry] at edge
  exact ⟨znth source i, mem_range_of_kpair_mem (maps.1.znth index), edge⟩

theorem source_member {graph source target x : V} (maps : MapsTuple graph source target)
    (member : x ∈ range source) : ∃ y ∈ range target, (⟨x, y⟩ₖ : V) ∈ graph := by
  obtain ⟨y, member, edge⟩ := maps.reverse.target_member member
  exact ⟨y, member, reverseGraph_entry.mp edge⟩

theorem image_eq {graph source target : V} (maps : MapsTuple graph source target)
    (function : IsFunction graph) : image graph (range source) = range target := by
  let _ := function
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro member
    obtain ⟨x, sourceIn, edge⟩ := mem_relationImage.mp member
    obtain ⟨z, targetIn, other⟩ := maps.source_member sourceIn
    exact IsFunction.unique other edge ▸ targetIn
  · intro member
    obtain ⟨x, sourceIn, edge⟩ := maps.target_member member
    exact mem_relationImage.mpr ⟨x, sourceIn, edge⟩

end OpenTuring.SetTheory.Graphs.MapsTuple
