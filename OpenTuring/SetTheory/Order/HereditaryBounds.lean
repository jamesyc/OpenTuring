module
public import OpenTuring.SetTheory.Order.CardinalUnion
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Hereditary size bounds expressed through the model's represented
transitive closure. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def HereditaryBound (x k : V) : Prop := TransitiveClosure.transClosure ({x} : V) ≤# k

theorem hereditaryBound_defined : ℒₛₑₜ-relation[V] (HereditaryBound : V → V → Prop) := by
  unfold HereditaryBound
  definability

theorem hereditaryCarrier_self (x : V) : x ∈ TransitiveClosure.transClosure ({x} : V) :=
  TransitiveClosure.self_subset_transClosure x (mem_singleton_iff.mpr rfl)

theorem hereditaryCarrier_subset {x S : V} (transitive : IsTransitive S) (inside : x ∈ S) :
    TransitiveClosure.transClosure ({x} : V) ⊆ S := by
  have included : ({x} : V) ⊆ S := fun y hy => (mem_singleton_iff.mp hy).symm ▸ inside
  have result := TransitiveClosure.transClosure_monotonic included
  rw [(TransitiveClosure.transClosure_eq_self_iff).mpr transitive] at result
  exact result

theorem HereditaryBound.of_transitive {x S k : V} (transitive : IsTransitive S)
    (inside : x ∈ S) (small : S ≤# k) : HereditaryBound x k :=
  (cardLE_of_subset (hereditaryCarrier_subset transitive inside)).trans small

theorem HereditaryBound.cardLE {x k : V} (bound : HereditaryBound x k) : x ≤# k :=
  (cardLE_of_subset ((inferInstance :
    IsTransitive (TransitiveClosure.transClosure ({x} : V))).transitive x
      (hereditaryCarrier_self x))).trans bound

theorem singleton_cardLE_infinite {x k : V} (infinite : (ω : V) ⊆ k) : ({x} : V) ≤# k := by
  apply cardLE_of_definable (fun _ : V => (∅ : V)) (by definability)
  · exact fun _ _ => infinite ∅ empty_mem_ω
  · exact fun a ha b hb _ => (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm

theorem HereditaryBound.subset (order : DefinableGlobalWellOrder V) {a b k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (bound : HereditaryBound a k) (included : b ⊆ a) : HereditaryBound b k := by
  let carrier := TransitiveClosure.transClosure ({a} : V)
  have transitive : IsTransitive carrier := inferInstance
  have aIn : a ∈ carrier := hereditaryCarrier_self a
  have elements : b ⊆ carrier := fun x hx => transitive.transitive a aIn x (included x hx)
  have padded : IsTransitive (({b} : V) ∪ carrier) := by
    constructor
    intro x xIn y yIn
    apply mem_union_iff.mpr
    rcases mem_union_iff.mp xIn with single | old
    · rw [mem_singleton_iff.mp single] at yIn
      exact .inr (elements y yIn)
    · exact .inr (transitive.transitive x old y yIn)
  have size : (({b} : V) ∪ carrier) ≤# k := order.binaryUnion_cardLE ordinal infinite
    (singleton_cardLE_infinite infinite) bound
  exact HereditaryBound.of_transitive padded
    (mem_union_iff.mpr (.inl (mem_singleton_iff.mpr rfl))) size

end OpenTuring.SetTheory.Order
