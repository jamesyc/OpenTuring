module
public import OpenTuring.SetTheory.Supported.CoordinateOrder
public import OpenTuring.SetTheory.Order.ClosedPoolOrder

/-! Reservoir and descriptor-code data of a label remain in its closed
host pool, by the actual nested ordered-pair representation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported.Pool

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem reservoir_before (order : DefinableGlobalWellOrder V) {label : V} (formed : IsLabel label) :
    order.relation (reservoir label) label := by
  obtain ⟨r, s, p, t, rfl⟩ := formed
  rw [reservoir_code]
  exact order.trans (order.first_before_pair r (⟨s, ⟨p, t⟩ₖ⟩ₖ : V))
    (order.second_before_pair 1 (⟨r, ⟨s, ⟨p, t⟩ₖ⟩ₖ⟩ₖ : V))

theorem slot_code_before (order : DefinableGlobalWellOrder V) {label code tuple : V}
    (formed : IsLabel label) (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V)) : order.relation code label := by
  obtain ⟨r, s, p, t, rfl⟩ := formed
  rw [slot_code] at slot
  rw [slot]
  exact order.trans (order.first_before_pair code tuple) (Pool.label_slot_before order r _ p t)

theorem reservoir_in_pool {order : DefinableGlobalWellOrder V} {pool label : V}
    (closed : ClosedPool order pool) (inside : label ∈ pool) (formed : IsLabel label) : reservoir label ∈ pool :=
  closed.initial inside (reservoir_before order formed)

theorem slot_code_in_pool {order : DefinableGlobalWellOrder V} {pool label code tuple : V}
    (closed : ClosedPool order pool) (inside : label ∈ pool) (formed : IsLabel label)
    (slot : Pool.slot label = (⟨code, tuple⟩ₖ : V)) : code ∈ pool :=
  closed.initial inside (slot_code_before order formed slot)

end OpenTuring.SetTheory.Supported.Pool
