module
public import Foundation.FirstOrder.SetTheory.FunctionSet

/-! First-order formulas for ordered-pair lookup and function-set membership. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def atDef : SetTheorySemisentence 3 := “g x y. ∃ p ∈ g, !kpair.dfn p x y”

/-- The graph g represents a function from X into Y. -/
def functionGraph : SetTheorySemisentence 3 := f“g Y X. g ∈ !function.dfn Y X”

/-- The graph obtained by first applying the left relation and then the right. -/
def composeDef : SetTheorySemisentence 3 :=
  “out f g. ∀ p, p ∈ out ↔ ∃ x y z,
    (∃ a ∈ f, !kpair.dfn a x y) ∧ (∃ b ∈ g, !kpair.dfn b y z) ∧ !kpair.dfn p x z”

section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem at_defines :
    Defined (fun v : Fin 3 → V => ⟨v 1, v 2⟩ₖ ∈ v 0) atDef :=
  .mk fun v => by simp [atDef, kpair.defined.iff]

theorem functionGraph_eval (g Y X : V) : functionGraph.Evalb ![g, Y, X] ↔ g ∈ Y ^ X := by
  simp [functionGraph, function.defined.iff]

theorem functionGraph_defines :
    Defined (fun v : Fin 3 → V => v 0 ∈ v 1 ^ v 2) functionGraph :=
  .mk (IsDefinedBy.of_vec_three functionGraph_eval)

theorem compose_defines : ℒₛₑₜ-function₂[V] SetTheory.compose via composeDef := by
  refine .mk fun v => ?_
  change composeDef.Evalb v ↔ v 0 = SetTheory.compose (v 1) (v 2)
  rw [mem_ext_iff]
  simp [composeDef, kpair.defined.iff, mem_compose_iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

end

end OpenTuring.SetTheory.Graphs
