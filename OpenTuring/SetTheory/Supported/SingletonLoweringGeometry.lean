module
public import OpenTuring.SetTheory.Supported.Markers
public import OpenTuring.SetTheory.Supported.DerivativeOperations

/-! Geometry used to lower a singleton support. The finite dependency closure
of a support raised from a proper lower level is marked. Its label paths
therefore have an earlier point, so raising the closure creates no new
colours and preserves closure under the actual coordinate tuples. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Marked.label_path_ne_singleton {marker token : V} (marked : Marked marker token)
    (label : Pool.IsLabel (tokenVertex token)) : tokenPath token ≠ ({marker} : V) := by
  intro same
  obtain ⟨earlier,member,before⟩ := marked.2 label
  have equal : earlier = marker := mem_singleton_iff.mp (same ▸ member)
  exact mem_irrefl marker (equal ▸ before)

theorem Marked.label_tail_nonempty {pool level marker token : V}
    (typed : TokenAt pool level token) (marked : Marked marker token)
    (label : Pool.IsLabel (tokenVertex token)) : IsNonempty (pathTail (tokenPath token)) :=
  ⟨marker,marked_parent_in_tail typed label marked⟩

theorem raiseSupport_marked {pool old level points : V} (proper : old ≠ 0) (above : old ∈ level) :
    ∀ token ∈ raiseSupport pool old level points, Marked level token := by
  intro token member
  obtain ⟨source,_,typed,rfl⟩ := (raiseSupport_member ..).mp member
  exact raiseToken_marked typed proper above

theorem raised_closure_marked {order : DefinableGlobalWellOrder V}
    {pool books old level points closure : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : old ≠ 0) (above : old ∈ level)
    (finite : InternallyFinite points) (typed : points ⊆ tokens pool old)
    (generated : TokenClosure pool books level (raiseSupport pool old level points) closure) :
    ∀ token ∈ closure, Marked level token :=
  tokenClosure_marked closed index books (raiseSupport_finite closed index ordinal above finite typed)
    (raiseSupport_typed closed index ordinal above) generated (raiseSupport_marked proper above)

theorem raised_closure_no_singleton_label {order : DefinableGlobalWellOrder V}
    {pool books old level points closure : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : old ≠ 0) (above : old ∈ level)
    (finite : InternallyFinite points) (typed : points ⊆ tokens pool old)
    (generated : TokenClosure pool books level (raiseSupport pool old level points) closure)
    {token : V} (member : token ∈ closure) (label : Pool.IsLabel (tokenVertex token)) :
    tokenPath token ≠ ({level} : V) :=
  Marked.label_path_ne_singleton
    (raised_closure_marked closed index ordinal proper above finite typed generated token member) label

theorem marked_colours_raise_iff {order : DefinableGlobalWellOrder V}
    {pool books old level marker token : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (proper : old ≠ 0) (above : old ∈ level)
    (typed : TokenAt pool old token) (marked : Marked marker token) :
    Coloured pool books level (raiseToken token level) ↔ Coloured pool books old token := by
  constructor
  · intro coloured
    have label : Pool.IsLabel (tokenVertex token) := by
      simpa only [raiseToken_vertex] using coloured.2.1
    exact coloured.of_raise typed proper ordinal above (marked.label_tail_nonempty typed label)
  · exact fun coloured => coloured.raise closed index ordinal above

theorem PartialIso.marked {pool books level graph source target marker : V}
    (iso : PartialIso pool books level graph) (edge : (⟨source,target⟩ₖ : V) ∈ graph)
    (marked : Marked marker source) : Marked marker target := by
  refine ⟨iso.paths edge ▸ marked.1,?_⟩
  intro label
  obtain ⟨earlier,member,before⟩ := marked.2 ((iso.labels edge).mpr label)
  exact ⟨earlier,iso.paths edge ▸ member,before⟩

theorem ClosedTokens.raise_marked {order : DefinableGlobalWellOrder V}
    {pool books old level points marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (formed : ClosedTokens pool books old points)
    (marked : ∀ token ∈ points, Marked marker token) :
    ClosedTokens pool books level (raiseSupport pool old level points) := by
  refine ⟨fun token member => (mem_tokens ..).mp
    (raiseSupport_typed closed index ordinal above token member),?_⟩
  intro token member child childIn
  obtain ⟨source,sourceIn,sourceTyped,rfl⟩ := (raiseSupport_member ..).mp member
  by_cases coloured : Coloured pool books level (raiseToken source level)
  · have original := (marked_colours_raise_iff closed index ordinal proper above sourceTyped
      (marked source sourceIn)).mp coloured
    have coordinates := original.coordinates_raise closed oldIndex index ordinal above
    have high := coloured.coordinates_typed closed index
    have low := original.coordinates_typed closed oldIndex
    rw [coloured.children_eq] at childIn
    obtain ⟨i,entry⟩ := mem_range_iff.mp childIn
    have available := coordinates.1 ▸ high.sequence.lt_lh_of_mem entry
    have same : child = raiseToken (znth (parentCoordinates pool source) i) level :=
      (high.sequence.znth_eq_of_mem entry).symm.trans (coordinates.2 i available)
    have oldChild : znth (parentCoordinates pool source) i ∈ points :=
      formed.2 source sourceIn _ (original.children_eq.symm ▸ mem_range_of_kpair_mem (low.sequence.znth available))
    rw [same]
    exact (raiseSupport_member ..).mpr ⟨_,oldChild,formed.1 _ oldChild,rfl⟩
  · rw [coordinateChildren_of_uncoloured coloured] at childIn
    exact (not_mem_empty childIn).elim

end OpenTuring.SetTheory.Supported
