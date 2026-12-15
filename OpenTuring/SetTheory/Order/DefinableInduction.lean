module
public import OpenTuring.SetTheory.Order.GlobalWellOrder

/-! Induction for internally definable predicates follows from the
class-minimum law.  No external well-foundedness is asserted. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.DefinableGlobalWellOrder

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] (order : DefinableGlobalWellOrder V)

theorem induction {P : V → Prop} (defined : ℒₛₑₜ-predicate[V] P)
    (step : ∀ x, (∀ y, order.relation y x → P y) → P x) : ∀ x, P x := by
  classical
  intro x
  by_contra missing
  obtain ⟨a, absent, least⟩ := order.least (fun y => ¬P y) (by definability) ⟨x, missing⟩
  apply absent (step a ?_)
  intro b before
  by_contra failed
  rcases least b failed with same | reverse
  · exact order.irrefl a (same.symm ▸ before)
  · exact order.asymmetric before reverse

end OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
