module
public import OpenTuring.SetTheory.Order.SuccessorCardinal
public import OpenTuring.SetTheory.Order.LimitOrdinals

/-! The internal successor of an infinite cardinal bound is an
uncountable limit ordinal, with the expected strict size criterion. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ordinal_mem_successorCardinal {a k : V} (ordinal : IsOrdinal a) (small : a ≤# k) :
    a ∈ successorCardinal k := by
  have below : ordinal.toOrdinal < (successorCardinal_ordinal k).toOrdinal := by
    apply lt_of_not_ge
    intro included
    exact successorCardinal_not_cardLE k ((cardLE_of_subset included).trans small)
  exact below

theorem omega_mem_successorCardinal {k : V} (infinite : (ω : V) ⊆ k) :
    (ω : V) ∈ successorCardinal k :=
  ordinal_mem_successorCardinal (inferInstance : IsOrdinal (ω : V)) (cardLE_of_subset infinite)

theorem successorCardinal_nonzero {k : V} (infinite : (ω : V) ⊆ k) : successorCardinal k ≠ ∅ :=
  fun same => not_mem_empty (same ▸ omega_mem_successorCardinal infinite)

theorem successorCardinal_limit {k : V} (infinite : (ω : V) ⊆ k) :
    successorCardinal k ≠ SetTheory.succ (⋃ˢ (successorCardinal k)) := by
  apply not_successor_of_closed
  intro x member
  exact (successorCardinal_initial k).successor_below
    ((successorCardinal_ordinal k).transitive _ (omega_mem_successorCardinal infinite))
    member

end OpenTuring.SetTheory.Order
