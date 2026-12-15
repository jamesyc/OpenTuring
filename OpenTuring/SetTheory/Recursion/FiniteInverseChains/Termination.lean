module
public import OpenTuring.SetTheory.Recursion.FiniteInverseChains.Basic

/-! A descending definable witness forces a partial inverse to terminate
along an internally finite chain.  The induction is the host's first-order
class induction, including at nonstandard elements. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.FiniteInverseChains

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem terminates (order : DefinableGlobalWellOrder V)
    {relation witness : V → V → Prop}
    (relationDefined : ℒₛₑₜ-relation[V] relation)
    (witnessDefined : ℒₛₑₜ-relation[V] witness)
    (hasWitness : ∀ state, (∃ next, relation state next) → ∃ label, witness state label)
    (descends : ∀ state next label, relation state next → witness state label →
      (∃ after, relation next after) → ∃ earlier, witness next earlier ∧ order.relation earlier label) :
    ∀ state, ∃ depth, HasDepth relation state depth := by
  classical
  let _ := witnessDefined
  let _ := hasDepth_defined relationDefined
  have witnessed : ∀ label state, witness state label → ∃ depth, HasDepth relation state depth := by
    refine order.induction (P := fun label => ∀ state, witness state label →
      ∃ depth, HasDepth relation state depth) (by definability) ?_
    intro label prior state marked
    by_cases available : ∃ next, relation state next
    · obtain ⟨next,edge⟩ := available
      by_cases continuing : ∃ after, relation next after
      · obtain ⟨earlier,mark,less⟩ := descends state next label edge marked continuing
        obtain ⟨depth,chain⟩ := prior earlier less next mark
        exact ⟨succ depth,chain.extend edge⟩
      · exact ⟨succ 0,(HasDepth.zero (by simpa only [not_exists] using continuing)).extend edge⟩
    · exact ⟨0,HasDepth.zero (by simpa only [not_exists] using available)⟩
  intro state
  by_cases available : ∃ next, relation state next
  · obtain ⟨label,marked⟩ := hasWitness state available
    exact witnessed label state marked
  · exact ⟨0,HasDepth.zero (by simpa only [not_exists] using available)⟩

end OpenTuring.SetTheory.Recursion.FiniteInverseChains
