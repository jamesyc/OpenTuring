module
public import Foundation.FirstOrder.SetTheory.Ordinal
public import OpenTuring.SetTheory.Recursion.FoundationSemantics

/-! Successor closure characterizes the limit case needed by internal
hierarchy and collapse inductions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem successor_mem_of_limit {a b : V} (ordinal : IsOrdinal a)
    (limit : a ≠ SetTheory.succ (⋃ˢ a)) (inside : b ∈ a) : SetTheory.succ b ∈ a := by
  let _ := ordinal
  have belowOrdinal : IsOrdinal b := IsOrdinal.of_mem inside
  let _ := belowOrdinal
  have included : SetTheory.succ b ⊆ a := Ordinal.subset_succ_iff.mpr inside
  rcases IsOrdinal.subset_iff.mp included with same | before
  · have joined : ⋃ˢ a = b := by rw [← same, union_successor belowOrdinal]
    exact (limit (same.symm.trans (congrArg SetTheory.succ joined.symm))).elim
  · exact before

theorem not_successor_of_closed {a : V}
    (closed : ∀ x ∈ a, SetTheory.succ x ∈ a) : a ≠ SetTheory.succ (⋃ˢ a) := by
  intro same
  have topIn : ⋃ˢ a ∈ a := (congrArg (fun t : V => ⋃ˢ a ∈ t) same).mpr (mem_succ_self _)
  have nextIn := closed (⋃ˢ a) topIn
  exact mem_irrefl a ((congrArg (fun t : V => t ∈ a) same).mpr nextIn)

end OpenTuring.SetTheory.Order
