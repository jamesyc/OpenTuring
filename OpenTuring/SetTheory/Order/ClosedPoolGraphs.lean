module
public import OpenTuring.SetTheory.Order.ClosedPoolOperations
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! Domains and ranges of represented graphs remain in a closed pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.ClosedPool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem graphDomain {order : DefinableGlobalWellOrder V} {pool graph : V}
    (closed : ClosedPool order pool) (inside : graph ∈ pool) : domain graph ∈ pool := by
  apply closed.subsets _ (closed.sUnion (closed.sUnion inside))
  intro x member
  obtain ⟨y, edge⟩ := mem_domain_iff.mp member
  exact mem_sUnion_sUnion_of_kpair_mem_left edge

theorem graphRange {order : DefinableGlobalWellOrder V} {pool graph : V}
    (closed : ClosedPool order pool) (inside : graph ∈ pool) : SetTheory.range graph ∈ pool := by
  apply closed.subsets _ (closed.sUnion (closed.sUnion inside))
  intro y member
  obtain ⟨x, edge⟩ := mem_range_iff.mp member
  exact mem_sUnion_sUnion_of_kpair_mem_right edge

theorem reverseGraph {order : DefinableGlobalWellOrder V} {pool graph : V}
    (closed : ClosedPool order pool) (inside : graph ∈ pool) : Graphs.reverseGraph graph ∈ pool := by
  apply closed.subsets _ (closed.prod (closed.graphRange inside) (closed.graphDomain inside))
  exact fun _ member => (Graphs.mem_boundedRelationGraph.mp member).1

end OpenTuring.SetTheory.Order.ClosedPool
