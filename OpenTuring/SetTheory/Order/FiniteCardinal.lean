module
public import OpenTuring.SetTheory.Graphs.CardinalRemoval
public import OpenTuring.SetTheory.Order.OrdinalCardinal

/-! Finite pigeonhole arguments over the model's own natural numbers. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem successor_not_cardLE_nat : ∀ n ∈ (ω : V), ¬SetTheory.succ n ≤# n := by
  apply naturalNumber_induction (P := fun n => ¬SetTheory.succ n ≤# n)
  · definability
  · rintro ⟨f, fn, _⟩
    obtain ⟨y, inZero, _⟩ := exists_of_mem_function fn 0 (mem_succ_self 0)
    simp only [zero_def, not_mem_empty] at inZero
  · intro n _ previous injection
    exact previous (cardLE_remove_insert (mem_irrefl (SetTheory.succ n)) injection)

theorem omega_not_cardLE_nat {n : V} (natural : n ∈ (ω : V)) : ¬(ω : V) ≤# n := by
  intro injection
  exact successor_not_cardLE_nat n natural
    ((cardLE_of_subset ((IsTransitive.ω (V := V)).transitive (SetTheory.succ n)
      (ω_succ_closed natural))).trans injection)

theorem omega_initialOrdinal : IsInitialOrdinal (ω : V) := by
  refine ⟨inferInstance, ?_⟩
  intro a ordinal injection
  rcases le_or_gt (Ordinal.ω (V := V)) ordinal.toOrdinal with included | below
  · exact included
  · exact (omega_not_cardLE_nat below injection).elim

theorem IsInitialOrdinal.finite_or_infinite {k : V} (initial : IsInitialOrdinal k) :
    k ∈ (ω : V) ∨ (ω : V) ⊆ k := by
  rcases lt_or_ge initial.1.toOrdinal (Ordinal.ω (V := V)) with below | above
  · exact .inl below
  · exact .inr above

end OpenTuring.SetTheory.Order
