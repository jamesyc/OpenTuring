module
public import OpenTuring.SetTheory.Order.GlobalWellOrder
public import OpenTuring.SetTheory.Graphs.FunctionImage

/-! Internal closed pools for constructions with finite supports.  All
functions in the range clause are represented sets in the host. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure ClosedPool (order : DefinableGlobalWellOrder V) (pool : V) : Prop where
  transitive : IsTransitive pool
  omega : (ω : V) ∈ pool
  subsets : ∀ a ∈ pool, ∀ b, b ⊆ a → b ∈ pool
  ranges : ∀ domain ∈ pool, ∀ graph, graph ∈ pool ^ domain →
    ∃ bound ∈ pool, range graph ⊆ bound
  segments : ∀ a ∈ pool, order.segment a ∈ pool

theorem closedPool_iff (order : DefinableGlobalWellOrder V) (pool : V) :
    ClosedPool order pool ↔ IsTransitive pool ∧ (ω : V) ∈ pool ∧
      (∀ a ∈ pool, ∀ b, b ⊆ a → b ∈ pool) ∧
      (∀ domain ∈ pool, ∀ graph, graph ∈ pool ^ domain → ∃ bound ∈ pool, range graph ⊆ bound) ∧
      (∀ a ∈ pool, order.segment a ∈ pool) :=
  ⟨fun h => ⟨h.transitive, h.omega, h.subsets, h.ranges, h.segments⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem closedPool_defined (order : DefinableGlobalWellOrder V) :
    ℒₛₑₜ-predicate[V] (ClosedPool order) := by
  let segmentDef := order.segment_defined
  have defined : ℒₛₑₜ-predicate[V] (fun pool : V => IsTransitive pool ∧ (ω : V) ∈ pool ∧
      (∀ a ∈ pool, ∀ b, b ⊆ a → b ∈ pool) ∧
      (∀ domain ∈ pool, ∀ graph, graph ∈ pool ^ domain → ∃ bound ∈ pool, range graph ⊆ bound) ∧
      (∀ a ∈ pool, order.segment a ∈ pool)) := by definability
  exact defined.of_iff fun v => closedPool_iff order v

namespace ClosedPool

variable {order : DefinableGlobalWellOrder V} {pool : V} (closed : ClosedPool order pool)

include closed

theorem natural {n : V} (finite : n ∈ (ω : V)) : n ∈ pool :=
  closed.transitive.transitive ω closed.omega n finite

theorem empty : (∅ : V) ∈ pool := closed.natural empty_mem_ω

theorem range {domain graph : V} (domainIn : domain ∈ pool) (function : graph ∈ pool ^ domain) :
    range graph ∈ pool := by
  obtain ⟨bound, inPool, included⟩ := closed.ranges domain domainIn graph function
  exact closed.subsets bound inPool _ included

theorem replacement {domain : V} (domainIn : domain ∈ pool) (f : V → V)
    (defined : ℒₛₑₜ-function₁[V] f) (inside : ∀ x ∈ domain, f x ∈ pool) :
    repl f defined domain ∈ pool := by
  rw [← range_functionGraphOver domain f defined]
  exact closed.range domainIn (functionGraphOver_function domain pool f defined inside)

end ClosedPool
end OpenTuring.SetTheory.Order
