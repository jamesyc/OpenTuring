module
public import OpenTuring.SetTheory.Supported.IncidenceBoundaries
public import OpenTuring.SetTheory.Supported.PoolRestriction
public import OpenTuring.SetTheory.Order.FiniteProjections

/-! Finite incidence boundaries stay in a smaller closed pool whenever
the current images lie in that pool; the old domain need not lie there. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem TokenAt.restrict_of_mem {order : DefinableGlobalWellOrder V} {big small level token : V}
    (closed : ClosedPool order small) (index : level ∈ small) (typed : TokenAt big level token)
    (inside : token ∈ small) : TokenAt small level token := by
  have before : order.relation (tokenVertex token) token := by
    conv_rhs => rw [typed.1]
    exact order.first_before_pair ..
  exact typed.restrict closed index (closed.initial inside before)

theorem vertexSet_in_small {order : DefinableGlobalWellOrder V} {small level graph : V}
    (closed : ClosedPool order small) (finite : InternallyFinite graph) (function : IsFunction graph)
    (images : ∀ token ∈ range graph, TokenAt small level token) : vertexSet (range graph) ∈ small := by
  apply closed.finite ((finite.graph_range function).image tokenVertex tokenVertex_defined)
  intro vertex member
  obtain ⟨token, tokenIn, rfl⟩ := (mem_vertexSet (range graph) vertex).mp member
  exact (images token tokenIn).vertex_in

end OpenTuring.SetTheory.Supported
