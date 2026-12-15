module
public import OpenTuring.SetTheory.Supported.DirectedUnions
public import OpenTuring.SetTheory.Graphs.IncreasingHistories
public import OpenTuring.SetTheory.Order.ClosedPoolHistories

/-! Increasing histories of partial path isomorphisms have an actual
partial-isomorphism union.  Proper predecessor unions remain in the pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem partialIso_historyUnion {pool books level seed history : V}
    (initial : PartialIso pool books level seed) (chain : IncreasingHistory seed history)
    (stages : ∀ i ∈ lh history, PartialIso pool books level (znth history i)) :
    PartialIso pool books level (historyUnion seed history) := by
  apply partialIso_directed_union (directed := chain.directed)
  intro graph member
  rcases mem_insert.mp member with same | old
  · exact same.symm ▸ initial
  · obtain ⟨i, edge⟩ := mem_range_iff.mp old
    exact chain.1.znth_eq_of_mem edge ▸ stages i (chain.1.lt_lh_of_mem edge)

theorem historyUnion_in_pool {order : DefinableGlobalWellOrder V} {pool seed enumeration vertex index history : V}
    {height : Ordinal V} (closed : ClosedPool order pool) (seedIn : seed ∈ pool)
    (collapse : MostowskiCollapse pool order.relation (height : V) enumeration)
    (atIndex : (⟨vertex, index⟩ₖ : V) ∈ enumeration) (seq : Seq history) (length : lh history = index)
    (stages : ∀ i ∈ index, znth history i ∈ pool) : historyUnion seed history ∈ pool :=
  closed.sUnion (closed.insert (closed.ordinal_history_range collapse atIndex seq length stages) seedIn)

end OpenTuring.SetTheory.Supported
