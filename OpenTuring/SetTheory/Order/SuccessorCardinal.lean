module
public import OpenTuring.SetTheory.Order.CardinalUnion
public import OpenTuring.SetTheory.Order.LeastOrdinalFunction
public import OpenTuring.SetTheory.Order.ModelHartogs

/-! The Hartogs successor of an internally well-orderable carrier and
its regular range bound in a model with a definable global order. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem nonInjection_defined : ℒₛₑₜ-relation[V] (fun k a : V => ¬a ≤# k) := by definability

theorem nonInjection_ordinal (k : V) : ∃ a : Ordinal V, ¬(a : V) ≤# k := by
  obtain ⟨a, ordinal, absent⟩ := OpenTuring.SetTheory.exists_ordinal_not_cardLE k
  exact ⟨ordinal.toOrdinal, absent⟩

noncomputable def successorCardinal (k : V) : V :=
  leastOrdinalFunction (fun k a : V => ¬a ≤# k) nonInjection_defined nonInjection_ordinal k

theorem successorCardinal_defined : ℒₛₑₜ-function₁[V] (successorCardinal : V → V) :=
  leastOrdinalFunction_defined nonInjection_defined nonInjection_ordinal

theorem successorCardinal_spec (k : V) :
    FirstOrdinal (fun k a : V => ¬a ≤# k) k (successorCardinal k) :=
  leastOrdinalFunction_spec nonInjection_defined nonInjection_ordinal k

theorem successorCardinal_ordinal (k : V) : IsOrdinal (successorCardinal k) :=
  (successorCardinal_spec k).1

theorem successorCardinal_not_cardLE (k : V) : ¬successorCardinal k ≤# k :=
  (successorCardinal_spec k).2.1

theorem below_successorCardinal_cardLE {k a : V} (below : a ∈ successorCardinal k) : a ≤# k := by
  classical
  by_contra missing
  have bound := (successorCardinal_spec k).2.2 a
    ((successorCardinal_ordinal k).of_mem below) missing
  exact mem_irrefl a (bound a below)

theorem successorCardinal_initial (k : V) : IsInitialOrdinal (successorCardinal k) := by
  refine ⟨successorCardinal_ordinal k, ?_⟩
  intro a ordinal injection
  rcases le_or_gt (successorCardinal_ordinal k).toOrdinal ordinal.toOrdinal with included | below
  · exact included
  · exact (successorCardinal_not_cardLE k (injection.trans (below_successorCardinal_cardLE below))).elim

theorem successorCardinal_above {k : V} (ordinal : IsOrdinal k) : k ∈ successorCardinal k := by
  have strict : ordinal.toOrdinal < (successorCardinal_ordinal k).toOrdinal := by
    apply lt_of_not_ge
    exact fun included => successorCardinal_not_cardLE k (cardLE_of_subset included)
  exact strict

theorem successorCardinal_mono {a b : V} (bound : a ≤# b) :
    successorCardinal a ⊆ successorCardinal b := by
  rcases le_or_gt (successorCardinal_ordinal a).toOrdinal (successorCardinal_ordinal b).toOrdinal with
    included | below
  · exact included
  · exact (successorCardinal_not_cardLE b ((below_successorCardinal_cardLE below).trans bound)).elim

namespace DefinableGlobalWellOrder

variable (order : DefinableGlobalWellOrder V)

include order

/-- Every internally represented function from a domain of cardinal at
most `k` into its successor has a range bounded below that successor. -/
theorem successorCardinal_range_bound {k domain f : V} (ordinal : IsOrdinal k)
    (infinite : (ω : V) ⊆ k) (small : domain ≤# k)
    (function : f ∈ successorCardinal k ^ domain) :
    ∃ bound ∈ successorCardinal k, ∀ x ∈ domain, value f x ∈ bound := by
  let values := range f
  have valuesSmall : values ≤# k := (order.range_cardLE_domain function).trans small
  have valuesIn : values ⊆ successorCardinal k := range_subset_of_mem_function function
  have eachSmall : ∀ a ∈ values, a ≤# k := fun a ha => below_successorCardinal_cardLE (valuesIn a ha)
  have unionSmall : (⋃ˢ values) ≤# k := order.union_cardLE ordinal infinite valuesSmall eachSmall
  have valuesOrdinal : ∀ a ∈ values, IsOrdinal a :=
    fun a ha => (successorCardinal_ordinal k).of_mem (valuesIn a ha)
  have unionOrdinal : IsOrdinal (⋃ˢ values) := IsOrdinal.sUnion valuesOrdinal
  have unionBelow : (⋃ˢ values) ∈ successorCardinal k := by
    have strict : unionOrdinal.toOrdinal < (successorCardinal_ordinal k).toOrdinal := by
      apply lt_of_not_ge
      intro included
      exact successorCardinal_not_cardLE k ((cardLE_of_subset included).trans unionSmall)
    exact strict
  have omegaIn : (ω : V) ⊆ successorCardinal k := subset_trans infinite
    ((successorCardinal_ordinal k).transitive k (successorCardinal_above ordinal))
  refine ⟨SetTheory.succ (⋃ˢ values),
    (successorCardinal_initial k).successor_below omegaIn unionBelow, ?_⟩
  intro x hx
  have hit : value f x ∈ values := value_mem_range function hx
  have included : value f x ⊆ ⋃ˢ values := subset_sUnion_of_mem hit
  let _ := valuesOrdinal _ hit
  let _ := unionOrdinal
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp included)

end DefinableGlobalWellOrder
end OpenTuring.SetTheory.Order
