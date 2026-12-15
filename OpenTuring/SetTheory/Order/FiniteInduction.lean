module
public import OpenTuring.SetTheory.Order.FiniteSets
public import OpenTuring.SetTheory.Graphs.CardinalRemoval

/-! Adjunction induction over the host's internally finite sets.  The
induction predicate must have an actual first-order definition. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.InternallyFinite

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem induction {P : V → Prop} (defined : ℒₛₑₜ-predicate[V] P) (empty : P ∅)
    (adjoin : ∀ A, InternallyFinite A → P A → ∀ a, P (Insert.insert a A))
    {S : V} (finite : InternallyFinite S) : P S := by
  classical
  let Q (n : V) := ∀ A, A ≤# n → P A
  have qDefined : ℒₛₑₜ-predicate[V] Q := by unfold Q; definability
  have all : ∀ n ∈ (ω : V), Q n := by
    apply naturalNumber_induction Q qDefined
    · intro A bound
      have zero : A = ∅ := by
        apply mem_ext_iff.mpr
        intro a
        constructor
        · intro member
          obtain ⟨graph, function, _⟩ := bound
          obtain ⟨value, inside, _⟩ := exists_of_mem_function function a member
          exact (not_mem_empty (by simpa only [zero_def] using inside)).elim
        · exact fun member => (not_mem_empty member).elim
      exact zero.symm ▸ empty
    · intro n natural previous A bound
      rcases eq_empty_or_isNonempty A with zero | populated
      · exact zero.symm ▸ empty
      obtain ⟨a, aIn⟩ := populated.nonempty
      let rest := sep A (fun x => x ≠ a) (by definability)
      have restSpec (x : V) : x ∈ rest ↔ x ∈ A ∧ x ≠ a := mem_sep_iff
      have fresh : a ∉ rest := fun member => ((restSpec a).mp member).2 rfl
      have restores : Insert.insert a rest = A := by
        apply mem_ext_iff.mpr
        intro x
        rw [mem_insert, restSpec]
        constructor
        · exact fun member => member.elim (fun same => same.symm ▸ aIn) And.left
        · intro member
          by_cases same : x = a
          · exact .inl same
          · exact .inr ⟨member, same⟩
      have smaller : rest ≤# n := by
        apply cardLE_remove_insert fresh
        rw [restores]
        exact bound
      exact restores ▸ adjoin rest ⟨n, natural, smaller⟩ (previous rest smaller) a
  obtain ⟨n, natural, bound⟩ := finite
  exact all n natural S bound

end OpenTuring.SetTheory.Order.InternallyFinite
