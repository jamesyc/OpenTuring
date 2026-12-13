module
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Iterate a set-coded graph along the model's natural numbers. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def graphIterationBlueprint : NaturalNumberRec.Blueprint 2 where
  zero := “y g k. y = k”
  succ := “y x n g k. !value.dfn y g x”

noncomputable def graphIterationConstruction : NaturalNumberRec.Construction V graphIterationBlueprint where
  zero := fun v => v 1
  succ := fun v _ x => value (v 0) x
  zero_defined := ⟨fun _ => by simp [graphIterationBlueprint]⟩
  succ_defined := ⟨fun _ => by simp [graphIterationBlueprint, value.defined.iff]⟩

noncomputable def iterateGraph (g a : V) : V → V := graphIterationConstruction.result ![g, a]

@[definability] theorem iterateGraph_definable (g a : V) : ℒₛₑₜ-function₁[V] (iterateGraph g a) := by
  let args : Fin 4 → SetTheorySemiterm V 2 := ![#0, #1, &g, &a]
  refine ⟨Rew.embSubsts args ▹ graphIterationBlueprint.resultDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have reads : Semiterm.val v id ∘ args = ![v 0, v 1, g, a] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  rw [reads]
  have h := (graphIterationConstruction (V := V)).result_defined.iff ![v 0, v 1, g, a]
  simpa [iterateGraph] using h

theorem iterateGraph_zero (g a : V) : iterateGraph g a 0 = a := graphIterationConstruction.result_zero _

theorem iterateGraph_succ (g a n : V) (hn : n ∈ (ω : V)) :
    iterateGraph g a (SetTheory.succ n) = value g (iterateGraph g a n) :=
  graphIterationConstruction.result_succ _ hn

theorem value_eq_of_unique {g x y : V} (entry : ⟨x, y⟩ₖ ∈ g)
    (unique : ∀ z, ⟨x, z⟩ₖ ∈ g → z = y) : value g x = y := by
  ext z
  simp only [value, mem_sep_iff, mem_sUnion_iff, mem_range_iff]
  exact ⟨fun h => by obtain ⟨w, hz, edge⟩ := h.2; exact unique w edge ▸ hz,
    fun hz => ⟨⟨y, ⟨x, entry⟩, hz⟩, y, hz, entry⟩⟩

theorem value_edge {g D x : V} (fn : g ∈ D ^ D) (inside : x ∈ D) :
    ⟨x, value g x⟩ₖ ∈ g := by
  obtain ⟨y, entry, unique⟩ := exists_unique_of_mem_function fn x inside
  exact value_eq_of_unique entry unique ▸ entry

end OpenTuring.SetTheory.Recursion
