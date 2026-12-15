module
public import OpenTuring.SetTheory.Order.WellOrderableCardinal
public import OpenTuring.SetTheory.Order.GlobalWellOrder

/-! Initial ordinals, using only represented injections. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsInitialOrdinal (k : V) : Prop :=
  IsOrdinal k ∧ ∀ a, IsOrdinal a → k ≤# a → k ⊆ a

theorem isInitialOrdinal_defined : ℒₛₑₜ-predicate[V] (IsInitialOrdinal : V → Prop) := by
  unfold IsInitialOrdinal
  definability

theorem IsInitialOrdinal.no_injection_below {k a : V}
    (initial : IsInitialOrdinal k) (below : a ∈ k) : ¬k ≤# a := by
  intro injection
  exact mem_irrefl a (initial.2 a (initial.1.of_mem below) injection a below)

theorem isInitialOrdinal_of_minimal {X : V} {k : Ordinal V}
    (same : X ≋ (k : V))
    (minimal : ∀ a : Ordinal V, X ≋ (a : V) → k ≤ a) : IsInitialOrdinal (k : V) := by
  refine ⟨k.ordinal, ?_⟩
  intro a ordinal injection
  by_cases included : (k : V) ⊆ a
  · exact included
  · have other : a ⊆ (k : V) := by
      rcases le_total k ordinal.toOrdinal with h | h
      · exact (included h).elim
      · exact h
    exact minimal ordinal.toOrdinal
      ⟨same.le.trans injection, (cardLE_of_subset other).trans same.ge⟩

theorem initialOrdinal_of_ordinal (a : Ordinal V) :
    ∃ k : V, IsInitialOrdinal k ∧ (a : V) ≋ k ∧ k ⊆ (a : V) := by
  obtain ⟨k, same, least⟩ := exists_minimal (fun k : V => (a : V) ≋ k)
    (by definability) ⟨a, CardEQ.refl _⟩
  exact ⟨k, isInitialOrdinal_of_minimal same least, same, least a (CardEQ.refl _)⟩

namespace DefinableGlobalWellOrder

variable (order : DefinableGlobalWellOrder V)

theorem internal_wellFounded (X : V) :
    OpenTuring.SetTheory.Collapse.InternallyWellFounded X order.relation := by
  intro subset _ populated
  have predicate : ℒₛₑₜ-predicate[V] (fun x => x ∈ subset) := by definability
  obtain ⟨x, inside, least⟩ := order.least (fun x => x ∈ subset) predicate populated.nonempty
  refine ⟨x, inside, ?_⟩
  intro y yIn before
  rcases least y yIn with rfl | after
  · exact order.irrefl x before
  · exact order.asymmetric after before

theorem ordinal_collapse (X : V) : ∃ a : Ordinal V, ∃ graph,
    OpenTuring.SetTheory.Collapse.MostowskiCollapse X order.relation (a : V) graph :=
  OpenTuring.SetTheory.Collapse.ordinal_collapse_of_well_order X order.relation order.defined
    (order.internal_wellFounded X) (fun a _ b _ => order.compare a b)

theorem segment_collapse (x : V) : ∃ a : Ordinal V, ∃ graph,
    OpenTuring.SetTheory.Collapse.MostowskiCollapse (order.segment x) order.relation (a : V) graph :=
  order.ordinal_collapse (order.segment x)

include order in
theorem initialOrdinal (X : V) : ∃ k : V, IsInitialOrdinal k ∧ X ≋ k := by
  obtain ⟨k, same, least⟩ := initialOrdinal_of_wellOrder X order.relation order.defined
    (order.internal_wellFounded X) (fun a _ b _ => order.compare a b)
  exact ⟨k, isInitialOrdinal_of_minimal same least, same⟩

end DefinableGlobalWellOrder
end OpenTuring.SetTheory.Order
