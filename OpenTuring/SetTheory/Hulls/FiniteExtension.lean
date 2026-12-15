module
public import OpenTuring.SetTheory.Order.FiniteInduction

/-! Internally finite iteration of monotone extensions.  Both the state
predicate and the extension/coverage relations have first-order definitions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Hulls

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem finite_extension {requirements : V} (finite : InternallyFinite requirements)
    (State : V → Prop) (stateDefined : ℒₛₑₜ-predicate[V] State)
    (Extends : V → V → Prop) (extendsDefined : ℒₛₑₜ-relation[V] Extends)
    (reflexive : ∀ state, Extends state state)
    (transitive : ∀ {first middle last}, Extends first middle → Extends middle last → Extends first last)
    (Covers : V → V → Prop) (coversDefined : ℒₛₑₜ-relation[V] Covers)
    (monotone : ∀ {first second point}, Extends first second → Covers first point → Covers second point)
    (each : ∀ point ∈ requirements, ∀ state, State state →
      ∃ next, State next ∧ Extends state next ∧ Covers next point) :
    ∀ state, State state → ∃ next, State next ∧ Extends state next ∧ ∀ point ∈ requirements, Covers next point := by
  let P (S : V) := S ⊆ requirements → ∀ state, State state →
    ∃ next, State next ∧ Extends state next ∧ ∀ point ∈ S, Covers next point
  have defined : ℒₛₑₜ-predicate[V] P := by
    let _ := stateDefined
    let _ := extendsDefined
    let _ := coversDefined
    unfold P
    definability
  have all : P requirements := by
    apply finite.induction defined
    · intro _ state good
      exact ⟨state, good, reflexive state, fun _ impossible => (not_mem_empty impossible).elim⟩
    · intro S _ previous point included state good
      have oldIncluded : S ⊆ requirements := fun x member => included x (mem_insert.mpr (.inr member))
      have pointIn : point ∈ requirements := included point (mem_insert.mpr (.inl rfl))
      obtain ⟨middle, middleGood, extendsFirst, coversOld⟩ := previous oldIncluded state good
      obtain ⟨last, lastGood, extendsSecond, coversPoint⟩ := each point pointIn middle middleGood
      refine ⟨last, lastGood, transitive extendsFirst extendsSecond, ?_⟩
      intro x member
      rcases mem_insert.mp member with same | old
      · exact same.symm ▸ coversPoint
      · exact monotone extendsSecond (coversOld x old)
  exact all (subset_refl requirements)

end OpenTuring.SetTheory.Hulls
