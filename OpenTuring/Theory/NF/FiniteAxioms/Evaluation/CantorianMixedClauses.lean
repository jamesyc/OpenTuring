module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianSelectorLaws
public import OpenTuring.SetTheory.Supported.CanonicalMixedGraphProjections
public import OpenTuring.SetTheory.Supported.TypedSingletonImages

/-! The three mixed-graph readback implications. Full-set representation
comes from one actual finite pointwise support; the final shape uses
equality of canonical indices for the named upper and lower objects. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianMixedClauses
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Actions OpenTuring.SetTheory.Supported.Tower
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open CantorianSelectors CanonicalEnumeration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
variable {context support : V}
variable (slice : ProperSlice top (fun i => Context.mixedLevels i context))
variable (sameDomain : domain order (Context.source ladder top context) = domain order (Context.target ladder top context))
variable (finite : InternallyFinite support)
variable (typed : support ⊆ tokens (pool ladder top) (Context.mixedLevels 4 context))
variable (fixedSource : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (Context.mixedLevels 4 context),
  Fixes moving support → Fixes (chainObjectMaps ladder top (fun i => Context.mixedLevels i context) moving 1)
    (Context.source ladder top context))
variable (fixedTarget : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (Context.mixedLevels 4 context),
  Fixes moving support → Fixes (chainObjectMaps ladder top (fun i => Context.mixedLevels i context) moving 0)
    (Context.target ladder top context))

include slice in
theorem source_typed
    (firstIn : SelectorContext.first context ∈ value (types ladder top) (Context.mixedLevels 2 context)) :
    Context.source ladder top context ⊆ value (types ladder top) (Context.mixedLevels 1 context) := by
  change objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (SelectorContext.first context) (Context.mixedLevels 1 context) ⊆ _
  exact extension_typed ladder top (height := Context.mixedLevels 2 context)
    (level := Context.mixedLevels 1 context) (slice.bounded 2) (slice.proper 2) (slice.proper 1)
    (slice.below (show NextSort (1 : Fin 5) 2 from rfl)) firstIn

include slice sameDomain finite typed fixedSource fixedTarget in
theorem contains_aligned {upper lower : V}
    (upperIn : upper ∈ Context.source ladder top context)
    (lowerIn : lower ∈ Context.target ladder top context)
    (aligned : index order (Context.source ladder top context) upper = index order (Context.target ladder top context) lower) :
    orderedObject ladder top (Context.mixedLevels 1 context) (Context.mixedLevels 2 context) (Context.mixedLevels 3 context)
      upper (singletonObject (Context.mixedLevels 0 context) lower) ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) (guarded ladder top 0 context)
        (Context.mixedLevels 3 context) := by
  rw [mixed_extension ladder top slice sameDomain finite typed fixedSource fixedTarget]
  exact mixedImage_aligned ladder top upperIn lowerIn aligned

include slice sameDomain finite typed fixedSource fixedTarget in
theorem first_mem {point : V}
    (firstIn : SelectorContext.first context ∈ value (types ladder top) (Context.mixedLevels 2 context))
    (member : point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (guarded ladder top 0 context) (Context.mixedLevels 3 context)) :
    pairProjection ladder top true (Context.mixedLevels 1 context) (Context.mixedLevels 2 context)
      (Context.mixedLevels 3 context) point ∈ Context.source ladder top context := by
  rw [mixed_extension ladder top slice sameDomain finite typed fixedSource fixedTarget] at member
  exact mixedImage_first_mem ladder top slice sameDomain (source_typed ladder top slice firstIn)
    (singletonPreimage_typed ladder top _ _ _) member

include slice sameDomain finite typed fixedSource fixedTarget in
theorem aligned_shape {point lower : V}
    (firstIn : SelectorContext.first context ∈ value (types ladder top) (Context.mixedLevels 2 context))
    (member : point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (guarded ladder top 0 context) (Context.mixedLevels 3 context))
    (lowerIn : lower ∈ Context.target ladder top context)
    (aligned : index order (Context.source ladder top context)
        (pairProjection ladder top true (Context.mixedLevels 1 context) (Context.mixedLevels 2 context) (Context.mixedLevels 3 context) point) =
      index order (Context.target ladder top context) lower) :
    point = orderedObject ladder top (Context.mixedLevels 1 context) (Context.mixedLevels 2 context) (Context.mixedLevels 3 context)
      (pairProjection ladder top true (Context.mixedLevels 1 context) (Context.mixedLevels 2 context) (Context.mixedLevels 3 context) point)
      (singletonObject (Context.mixedLevels 0 context) lower) := by
  rw [mixed_extension ladder top slice sameDomain finite typed fixedSource fixedTarget] at member
  exact mixedImage_aligned_shape ladder top slice sameDomain (source_typed ladder top slice firstIn)
    (singletonPreimage_typed ladder top _ _ _) member lowerIn aligned

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianMixedClauses
