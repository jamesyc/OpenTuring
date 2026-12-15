module
public import OpenTuring.SetTheory.Order.ClosedPools

/-! A closed pool contains every predecessor of each of its elements. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.ClosedPool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem initial {order : DefinableGlobalWellOrder V} {pool a b : V}
    (closed : ClosedPool order pool) (inside : a ∈ pool) (earlier : order.relation b a) : b ∈ pool :=
  closed.transitive.transitive (order.segment a) (closed.segments a inside) b
    ((order.segment_spec b a).mpr earlier)

end OpenTuring.SetTheory.Order.ClosedPool
