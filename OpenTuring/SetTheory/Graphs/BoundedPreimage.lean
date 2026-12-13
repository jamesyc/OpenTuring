module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! Bounded preimages of arbitrary set graphs, using Separation. -/
@[expose] public section

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (atDef at_defines)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Pull a set back along a set-coded relation, bounded by the supplied domain. -/
noncomputable def boundedPreimage (W graph A : V) : V :=
  sep W (fun t => ∃ u ∈ A, (⟨t, u⟩ₖ : V) ∈ graph) (by definability)

theorem mem_boundedPreimage {W graph A t : V} :
    t ∈ boundedPreimage W graph A ↔ t ∈ W ∧ ∃ u ∈ A, (⟨t, u⟩ₖ : V) ∈ graph :=
  mem_sep_iff

def boundedPreimageDef : SetTheorySemisentence 4 :=
  “Y W g A. ∀ t, t ∈ Y ↔ t ∈ W ∧ ∃ u ∈ A, !atDef g t u”

theorem boundedPreimage_defines : ℒₛₑₜ-function₃[V] boundedPreimage via boundedPreimageDef := by
  refine .mk fun v => ?_
  change boundedPreimageDef.Evalb v ↔ v 0 = boundedPreimage (v 1) (v 2) (v 3)
  rw [mem_ext_iff]
  simp [boundedPreimageDef, mem_boundedPreimage, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

instance boundedPreimage_definable : ℒₛₑₜ-function₃[V] boundedPreimage :=
  boundedPreimage_defines.to_definable

theorem boundedPreimage_section_definable (W A : V) :
    ℒₛₑₜ-function₁[V] (fun graph => boundedPreimage W graph A) :=
  DefinableFunction₃.comp (F := boundedPreimage) (DefinableFunction.const W)
    (DefinableFunction.projection 0) (DefinableFunction.const A)

end OpenTuring.SetTheory
