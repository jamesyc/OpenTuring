module
public import OpenTuring.SetTheory.Supported.PartialIsomorphisms
public import OpenTuring.SetTheory.Graphs.DirectedUnion

/-! Directed unions preserve all actual path-structure data, including
the entire represented coordinate tuples. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem partialIso_directed_union {pool books level family : V}
    (maps : ∀ graph ∈ family, PartialIso pool books level graph) (directed : DirectedGraphs family) :
    PartialIso pool books level (⋃ˢ family) where
  function := directed_union_isFunction (fun graph member => (maps graph member).function) directed
  injective := directed_union_injective (fun graph member => (maps graph member).injective) directed
  sourceClosed := by
    constructor
    · intro source member
      obtain ⟨target, edge⟩ := mem_domain_iff.mp member
      obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp edge
      exact (maps graph graphIn).source_type entry
    · intro source member child childIn
      obtain ⟨target, edge⟩ := mem_domain_iff.mp member
      obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp edge
      exact domain_mono (member_subset_sUnion graphIn) child
        ((maps graph graphIn).sourceClosed.2 source (mem_domain_of_kpair_mem entry) child childIn)
  targetClosed := by
    constructor
    · intro target member
      obtain ⟨source, edge⟩ := mem_range_iff.mp member
      obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp edge
      exact (maps graph graphIn).target_type entry
    · intro target member child childIn
      obtain ⟨source, edge⟩ := mem_range_iff.mp member
      obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp edge
      exact range_mono (member_subset_sUnion graphIn) child
        ((maps graph graphIn).targetClosed.2 target (mem_range_of_kpair_mem entry) child childIn)
  data := by
    intro source target member
    obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp member
    have data := (maps graph graphIn).data source target entry
    refine ⟨data.1, data.2.1, data.2.2.1, ?_⟩
    intro coloured
    have colours := data.2.2.2 coloured
    exact ⟨colours.1, colours.2.1, colours.2.2.mono (member_subset_sUnion graphIn)⟩
  incidence := by
    intro a b x y one two
    obtain ⟨first, firstIn, firstEdge⟩ := mem_sUnion_iff.mp one
    obtain ⟨second, secondIn, secondEdge⟩ := mem_sUnion_iff.mp two
    obtain ⟨next, nextIn, firstIncluded, secondIncluded⟩ := directed first firstIn second secondIn
    exact (maps next nextIn).incidence a b x y (firstIncluded _ firstEdge) (secondIncluded _ secondEdge)

end OpenTuring.SetTheory.Supported
