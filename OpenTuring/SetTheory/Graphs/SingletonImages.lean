module
public import OpenTuring.SetTheory.Graphs.RelationImages

/-! A represented function maps an internal singleton to the singleton
of its actual graph value. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem relationImage_singleton_of_entry {graph source target : V} (function : IsFunction graph)
    (entry : (⟨source, target⟩ₖ : V) ∈ graph) : image graph ({source} : V) = ({target} : V) := by
  let _ := function
  apply mem_ext_iff.mpr
  intro point
  constructor
  · intro member
    obtain ⟨x, xIn, edge⟩ := mem_relationImage.mp member
    have same : x = source := mem_singleton_iff.mp xIn
    subst x
    exact mem_singleton_iff.mpr (IsFunction.unique edge entry)
  · intro member
    exact mem_relationImage.mpr ⟨source, mem_singleton_iff.mpr rfl, (mem_singleton_iff.mp member).symm ▸ entry⟩

end OpenTuring.SetTheory.Graphs
