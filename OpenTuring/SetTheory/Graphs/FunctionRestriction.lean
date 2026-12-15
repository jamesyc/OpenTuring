module
public import OpenTuring.SetTheory.Graphs.BoundedRelation

/-! Restriction of an internal function to an explicitly contained domain. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem restrict_function {f A B C : V} (function : f ∈ C ^ B) (included : A ⊆ B) :
    (f ↾ A) ∈ C ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨old, x, xIn, y, rfl⟩ := mem_restrict_iff.mp hp
    exact mem_prod_iff.mpr ⟨x, xIn, y, (mem_of_mem_functions function old).2, rfl⟩
  · intro x hx
    simpa only [kpair_mem_restrict_iff, hx, and_true] using
      exists_unique_of_mem_function function x (included x hx)

end OpenTuring.SetTheory.Graphs
