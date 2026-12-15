module
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! A definable global order, with minima only for internally definable
classes and with internally represented predecessor segments. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

structure DefinableGlobalWellOrder (V : Type) [SetStructure V] where
  relation : V → V → Prop
  defined : ℒₛₑₜ-relation[V] relation
  irrefl : ∀ x, ¬relation x x
  trans : ∀ {x y z}, relation x y → relation y z → relation x z
  compare : ∀ x y, relation x y ∨ x = y ∨ relation y x
  membership : ∀ {x y}, x ∈ y → relation x y
  least : ∀ (P : V → Prop), (ℒₛₑₜ-predicate[V] P) → (∃ x, P x) →
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ relation x y
  segment : V → V
  segment_defined : ℒₛₑₜ-function₁[V] segment
  segment_spec : ∀ x y, x ∈ segment y ↔ relation x y

namespace DefinableGlobalWellOrder

variable {V : Type} [SetStructure V] (order : DefinableGlobalWellOrder V)

theorem asymmetric {x y : V} (xy : order.relation x y) : ¬order.relation y x :=
  fun yx => order.irrefl x (order.trans xy yx)

end DefinableGlobalWellOrder
end OpenTuring.SetTheory.Order
