module
public import OpenTuring.SetTheory.Actions.Support
public import OpenTuring.SetTheory.Order.FiniteInduction

/-! Common supports for an internally finite represented family.
The family of fixed-object predicates must be first-order definable.
Adjunction induction then constructs one actual host-finite support; the
indexing set need not be externally finite. -/
@[expose] public section
namespace OpenTuring.SetTheory.Actions
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem finite_support_union {carrier family parameters : V} {P : V → V → Prop}
    (finite : InternallyFinite parameters) (defined : ℒₛₑₜ-relation[V] P)
    (individual : ∀ parameter ∈ parameters,
      ∃ support, InternallyFinite support ∧ support ⊆ carrier ∧ Supports family (P parameter) support) :
    ∃ support, InternallyFinite support ∧ support ⊆ carrier ∧
      ∀ parameter ∈ parameters, Supports family (P parameter) support := by
  let Q (inputs : V) : Prop :=
    (∀ parameter ∈ inputs,
      ∃ support, InternallyFinite support ∧ support ⊆ carrier ∧ Supports family (P parameter) support) →
    ∃ support, InternallyFinite support ∧ support ⊆ carrier ∧
      ∀ parameter ∈ inputs, Supports family (P parameter) support
  have qDefined : ℒₛₑₜ-predicate[V] Q := by
    let _ := defined
    let _ := internallyFinite_defined (V := V)
    let _ := fixes_defined (V := V)
    unfold Q Supports
    definability
  have result : Q parameters := by
    apply finite.induction qDefined
    · intro _
      exact ⟨∅, InternallyFinite.empty, empty_subset _,
        fun _ member => (not_mem_empty member).elim⟩
    · intro previous _ ih added supports
      obtain ⟨old, oldFinite, oldTyped, oldSupports⟩ := ih
        (fun parameter inside => supports parameter (mem_insert.mpr (.inr inside)))
      obtain ⟨next, nextFinite, nextTyped, nextSupports⟩ :=
        supports added (mem_insert.mpr (.inl rfl))
      refine ⟨old ∪ next, oldFinite.union nextFinite, ?_, ?_⟩
      · intro point member
        exact (mem_union_iff.mp member).elim (oldTyped point) (nextTyped point)
      · intro parameter member
        rcases mem_insert.mp member with rfl | oldMember
        · exact nextSupports.mono (fun _ inside => mem_union_iff.mpr (.inr inside))
        · exact (oldSupports parameter oldMember).mono
            (fun _ inside => mem_union_iff.mpr (.inl inside))
  exact result individual

end OpenTuring.SetTheory.Actions
