module
public import OpenTuring.SetTheory.Order.FiniteSetBridge
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Ranges and graphs of functions with internally finite domains are
internally finite.  The codomain need not be finite. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.InternallyFinite

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem function_range {A B graph : V} (finite : InternallyFinite A) (function : graph ∈ B ^ A) :
    InternallyFinite (SetTheory.range graph) := by
  have defined : ℒₛₑₜ-function₁[V] (value graph) := by definability
  have same : SetTheory.range graph = repl (value graph) defined A := by
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro member
      obtain ⟨x, edge⟩ := mem_range_iff.mp member
      let _ := IsFunction.of_mem function
      exact (repl_spec defined).mpr
        ⟨x, (mem_of_mem_functions function edge).1, (value_of_entry edge).symm⟩
    · rintro member
      obtain ⟨x, inside, rfl⟩ := (repl_spec defined).mp member
      exact mem_range_iff.mpr ⟨x, function_value_entry function inside⟩
  exact same.symm ▸ finite.image (value graph) defined

theorem functionGraph {A B graph : V} (finite : InternallyFinite A) (function : graph ∈ B ^ A) :
    InternallyFinite graph := by
  have values := finite.function_range function
  have own := (IsFunction.of_mem function).mem_function
  have bound : graph ⊆ A ×ˢ SetTheory.range graph := by
    rw [← domain_eq_of_mem_function function]
    exact subset_prod_of_mem_function own
  exact (finite.prod values).mono bound

end OpenTuring.SetTheory.Order.InternallyFinite
