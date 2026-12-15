module
public import OpenTuring.SetTheory.Order.GlobalWellOrder

/-! A membership-extending order places both coordinates before their
Kuratowski ordered pair. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.DefinableGlobalWellOrder

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

theorem first_before_pair (x y : V) : order.relation x (⟨x, y⟩ₖ : V) := by
  have first : x ∈ ({x} : V) := mem_singleton_iff.mpr rfl
  have second : ({x} : V) ∈ (⟨x, y⟩ₖ : V) := by simp [kpair]
  exact order.trans (order.membership first) (order.membership second)

theorem second_before_pair (x y : V) : order.relation y (⟨x, y⟩ₖ : V) := by
  have first : y ∈ ({x, y} : V) := by simp
  have second : ({x, y} : V) ∈ (⟨x, y⟩ₖ : V) := by simp [kpair]
  exact order.trans (order.membership first) (order.membership second)

end OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
