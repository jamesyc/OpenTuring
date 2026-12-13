module

public import OpenTuring.Calculus.RelationEquations.Conservativity
public import OpenTuring.Calculus.RelationEquations.Rewriting

/-! Conservativity for the concrete acceptance equation. -/

@[expose] public section

namespace OpenTuring.Calculus.RelationEquations

namespace Derives

/-- Eliminating the closed definitions of `T` and `S` preserves and reflects
ground provability of the unchanged acceptance equation. -/
theorem acceptance_iff :
    Derives Manifest.final (.const .D) (.const .J) ↔
      Derives Manifest.preceding (.const .D) (.const .J) := by
  constructor
  · intro h
    apply complete
    intro A M hM
    exact sound M (M.models_final_of_preceding hM) h
  · intro h
    apply complete
    intro A M hM
    exact sound M.withStages (M.models_final_iff.mp hM) h

end Derives

theorem acceptance_chain_iff :
    RewriteChain Manifest.final (.const .D) (.const .J) ↔
      Derives Manifest.preceding (.const .D) (.const .J) :=
  ⟨fun h => Derives.acceptance_iff.mp h.derives,
   fun h => (Derives.acceptance_iff.mpr h).rewriteChain⟩

end OpenTuring.Calculus.RelationEquations
