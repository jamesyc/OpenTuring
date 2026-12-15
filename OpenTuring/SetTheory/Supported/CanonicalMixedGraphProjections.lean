module
public import OpenTuring.SetTheory.Supported.CanonicalMixedGraphs
public import OpenTuring.SetTheory.Supported.TypedPairProjections
public import OpenTuring.SetTheory.Supported.TypedSliceRestriction

/-! Projection readback for every member of a full canonical mixed graph,
including members not named by any term code. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open CanonicalEnumeration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem mixedImage_projections {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target point : V}
    (sameDomain : domain order source = domain order target)
    (sourceType : source ⊆ value (types ladder top) (levels 1))
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (inside : point ∈ mixedImage ladder top levels source target) :
    let first := pairProjection ladder top true (levels 1) (levels 2) (levels 3) point
    first ∈ source ∧ point =
      orderedObject ladder top (levels 1) (levels 2) (levels 3) first
        (singletonObject (levels 0) (matchValue order source target first)) := by
  obtain ⟨first,firstIn,rfl⟩ := (mem_mixedImage ladder top).mp inside
  have singleType := singleton_mem ladder top (slice.bounded 1) (slice.proper 0)
    (slice.below (show NextSort (0 : Fin 5) 1 from rfl)) (targetType _ (matchValue_mem order sameDomain firstIn))
  have read := pairProjection_first ladder top (slice.shift (smaller := 1) 1 (by decide))
    (sourceType _ firstIn) singleType
  change pairProjection ladder top true (levels 1) (levels 2) (levels 3)
    (mixedPoint ladder top levels source target first) = first at read
  simp only [read]
  exact ⟨firstIn,rfl⟩

theorem mixedImage_first_mem {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target point : V}
    (sameDomain : domain order source = domain order target)
    (sourceType : source ⊆ value (types ladder top) (levels 1))
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (inside : point ∈ mixedImage ladder top levels source target) :
    pairProjection ladder top true (levels 1) (levels 2) (levels 3) point ∈ source :=
  (mixedImage_projections ladder top slice sameDomain sourceType targetType inside).1

theorem mixedImage_aligned_shape {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target point lowerPoint : V}
    (sameDomain : domain order source = domain order target)
    (sourceType : source ⊆ value (types ladder top) (levels 1))
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (inside : point ∈ mixedImage ladder top levels source target)
    (lowerIn : lowerPoint ∈ target)
    (aligned : index order source (pairProjection ladder top true (levels 1) (levels 2) (levels 3) point) =
      index order target lowerPoint) :
    point = orderedObject ladder top (levels 1) (levels 2) (levels 3)
      (pairProjection ladder top true (levels 1) (levels 2) (levels 3) point) (singletonObject (levels 0) lowerPoint) := by
  have shape := (mixedImage_projections ladder top slice sameDomain sourceType targetType inside).2
  rwa [matchValue_of_index_eq order lowerIn aligned] at shape

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
