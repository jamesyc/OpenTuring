module
public import OpenTuring.SetTheory.Order.ClosedPoolOperations
public import OpenTuring.SetTheory.Order.FiniteGraphs

/-! Every internally finite represented sequence with entries in a
closed pool is itself an element of that pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.ClosedPool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {pool : V} (closed : ClosedPool order pool)

include closed

theorem sequence {s : V} (formed : Seq s) (short : lh s ∈ (ω : V)) (entries : SetTheory.range s ⊆ pool) : s ∈ pool := by
  have function : s ∈ SetTheory.range s ^ (lh s) := by
    rw [← formed.domain_eq]
    exact formed.IsFunction.mem_function
  have finite := (InternallyFinite.natural short).functionGraph function
  apply closed.finite finite
  intro p member
  let _ := formed.IsFunction
  obtain ⟨i, x, rfl⟩ := IsFunction.mem_eq_kpair member
  have indexNat : i ∈ (ω : V) := (inferInstance : IsTransitive (ω : V)).transitive
    (lh s) short i (formed.lt_lh_of_mem member)
  exact closed.orderedPair (closed.natural indexNat) (entries x (mem_range_iff.mpr ⟨i, member⟩))

end OpenTuring.SetTheory.Order.ClosedPool
