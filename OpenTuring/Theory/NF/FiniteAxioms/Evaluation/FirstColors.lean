module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors

/-! The first finite colouring is a represented triple of cutoff subsets:
atomic truth at the centre, and bad-support marker bits for the upper and
lower evaluated sets. Its palette depends only on the cutoff. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def firstPalette (cutoff : V) : V := ℘ cutoff ×ˢ ((℘ cutoff) ×ˢ (℘ cutoff))

noncomputable def firstColor (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff center : V) : V :=
  ⟨InternalAtoms.truthSet localAlgebra membership membershipDefined placement cutoff center,
    ⟨markerSet ladder top localAlgebra placement cutoff (NaturalOffsets.shift 2 center) (znth placement 0),
      markerSet ladder top localAlgebra placement cutoff (NaturalOffsets.shift 1 center) (znth placement 0)⟩ₖ⟩ₖ

theorem firstColor_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership) :
    ℒₛₑₜ-function₃[V] (firstColor ladder top localAlgebra membership membershipDefined) := by
  unfold firstColor
  apply Language.DefinableFunction₂.comp (F := kpair)
  · exact InternalAtoms.truthSet_defined localAlgebra membership membershipDefined
  · apply Language.DefinableFunction₂.comp (F := kpair)
    · apply Language.DefinableFunction₄.comp (hF := markerSet_defined ladder top localAlgebra)
      · exact Language.DefinableFunction.projection 0
      · exact Language.DefinableFunction.projection 1
      · exact Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 2)
          (Language.DefinableFunction.projection 2)
      · definability
    · apply Language.DefinableFunction₄.comp (hF := markerSet_defined ladder top localAlgebra)
      · exact Language.DefinableFunction.projection 0
      · exact Language.DefinableFunction.projection 1
      · exact Language.DefinableFunction₁.comp (hF := NaturalOffsets.shift_defined 1)
          (Language.DefinableFunction.projection 2)
      · definability

theorem firstColor_mem (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff center : V) :
    firstColor ladder top localAlgebra membership membershipDefined placement cutoff center ∈ firstPalette cutoff :=
  mem_prod_iff.mpr ⟨_,InternalAtoms.truthSet_mem_powerset localAlgebra membership membershipDefined _ _ _,
    _,mem_prod_iff.mpr ⟨_,markerSet_mem_powerset ladder top localAlgebra _ _ _ _,
      _,markerSet_mem_powerset ladder top localAlgebra _ _ _ _,rfl⟩,rfl⟩

theorem firstColor_truth (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {left right cutoff center other : V}
    (same : firstColor ladder top localAlgebra membership membershipDefined left cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined right cutoff other) :
    InternalAtoms.truthSet localAlgebra membership membershipDefined left cutoff center =
      InternalAtoms.truthSet localAlgebra membership membershipDefined right cutoff other := by
  exact (kpair_inj same).1

theorem firstColor_upper (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {left right cutoff center other : V}
    (same : firstColor ladder top localAlgebra membership membershipDefined left cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined right cutoff other) :
    markerSet ladder top localAlgebra left cutoff (NaturalOffsets.shift 2 center) (znth left 0) =
      markerSet ladder top localAlgebra right cutoff (NaturalOffsets.shift 2 other) (znth right 0) :=
  (kpair_inj (kpair_inj same).2).1

theorem firstColor_lower (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {left right cutoff center other : V}
    (same : firstColor ladder top localAlgebra membership membershipDefined left cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined right cutoff other) :
    markerSet ladder top localAlgebra left cutoff (NaturalOffsets.shift 1 center) (znth left 0) =
      markerSet ladder top localAlgebra right cutoff (NaturalOffsets.shift 1 other) (znth right 0) :=
  (kpair_inj (kpair_inj same).2).2

theorem firstColor_placement_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (cutoff center : V) :
    ℒₛₑₜ-function₁[V] (fun placement => firstColor ladder top localAlgebra membership membershipDefined placement cutoff center) :=
  Language.DefinableFunction₃.comp (hF := firstColor_defined ladder top localAlgebra membership membershipDefined)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const cutoff)
    (Language.DefinableFunction.const center)

noncomputable def firstColorGraph (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placements cutoff center : V) : V :=
  functionGraphOver placements
    (fun placement => firstColor ladder top localAlgebra membership membershipDefined placement cutoff center)
    (firstColor_placement_defined ladder top localAlgebra membership membershipDefined cutoff center)

theorem firstColorGraph_function (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placements cutoff center : V) :
    firstColorGraph ladder top localAlgebra membership membershipDefined placements cutoff center ∈
      firstPalette cutoff ^ placements :=
  functionGraphOver_function placements (firstPalette cutoff) _ _
    (fun placement _ => firstColor_mem ladder top localAlgebra membership membershipDefined placement cutoff center)

theorem firstColorGraph_value (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {placements cutoff center placement : V} (inside : placement ∈ placements) :
    value (firstColorGraph ladder top localAlgebra membership membershipDefined placements cutoff center) placement =
      firstColor ladder top localAlgebra membership membershipDefined placement cutoff center :=
  functionGraphOver_value placements _ _ inside

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
