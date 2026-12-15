module
public import OpenTuring.SetTheory.Supported.TypedRelationsTriples

/-! Readback of the constructed relations on their designated pair and
triple codes. The proofs use the actual injectivity theorems to eliminate
the witnesses in the full-extension characterizations. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem verticalCylinder_pair {levels : Fin 4 → V} (slice : ProperSlice top levels)
    {argument first second : V} (argumentIn : argument ∈ value (types ladder top) (levels 1))
    (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0)) :
    orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (verticalCylinderObject ladder top levels argument) (levels 2) ↔
      second ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0) := by
  rw [verticalCylinder_spec ladder top slice argumentIn (ordered_mem ladder top (slice.bounded 2) (slice.proper 2) first second)]
  constructor
  · rintro ⟨x,xIn,y,yIn,same,member⟩
    obtain ⟨rfl,rfl⟩ := ordered_injective ladder top (slice.bounded 2) (slice.proper 0)
      (slice.increases 0) (slice.increases 1) firstIn secondIn xIn yIn same
    exact member
  · intro member
    exact ⟨first,firstIn,second,secondIn,rfl,member⟩

theorem converse_pair {levels : Fin 4 → V} (slice : ProperSlice top levels)
    {argument first second : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0)) :
    orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (converseObject ladder top levels argument) (levels 2) ↔
      orderedObject ladder top (levels 0) (levels 1) (levels 2) second first ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  rw [converse_spec ladder top slice argumentIn (ordered_mem ladder top (slice.bounded 2) (slice.proper 2) first second)]
  constructor
  · rintro ⟨x,xIn,y,yIn,same,member⟩
    obtain ⟨rfl,rfl⟩ := ordered_injective ladder top (slice.bounded 2) (slice.proper 0)
      (slice.increases 0) (slice.increases 1) firstIn secondIn xIn yIn same
    exact member
  · intro member
    exact ⟨first,firstIn,second,secondIn,rfl,member⟩

theorem subsetRelation_pair {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {first second : V} (firstIn : first ∈ value (types ladder top) (levels 1))
    (secondIn : second ∈ value (types ladder top) (levels 1)) :
    orderedObject ladder top (levels 1) (levels 2) (levels 3) first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (subsetRelationObject ladder top levels) (levels 3) ↔
      ∀ object, object ∈ value (types ladder top) (levels 0) →
        object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first (levels 0) →
          object ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second (levels 0) := by
  rw [subsetRelation_spec ladder top slice (ordered_mem ladder top (slice.bounded 3) (slice.proper 3) first second)]
  constructor
  · rintro ⟨x,xIn,y,yIn,same,subset⟩
    obtain ⟨rfl,rfl⟩ := ordered_injective ladder top (slice.bounded 3) (slice.proper 1)
      (slice.increases 1) (slice.increases 2) firstIn secondIn xIn yIn same
    exact subset
  · intro subset
    exact ⟨first,firstIn,second,secondIn,rfl,subset⟩

theorem singletonLift_pair {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {argument first second : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0)) :
    orderedObject ladder top (levels 1) (levels 2) (levels 3)
        (singletonObject (levels 0) first) (singletonObject (levels 0) second) ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
        (singletonLiftObject ladder top levels argument) (levels 3) ↔
      orderedObject ladder top (levels 0) (levels 1) (levels 2) first second ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  have firstSingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) firstIn
  have secondSingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) secondIn
  rw [singletonLift_spec ladder top slice argumentIn (ordered_mem ladder top (slice.bounded 3) (slice.proper 3) _ _)]
  constructor
  · rintro ⟨x,xIn,y,yIn,same,member⟩
    have xSingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) xIn
    have ySingleIn := singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) yIn
    have both := ordered_injective ladder top (slice.bounded 3) (slice.proper 1) (slice.increases 1) (slice.increases 2)
      firstSingleIn secondSingleIn xSingleIn ySingleIn same
    obtain rfl := singletonObject_injective both.1
    obtain rfl := singletonObject_injective both.2
    exact member
  · intro member
    exact ⟨first,firstIn,second,secondIn,rfl,member⟩

theorem tripleProjection_triple (third : Bool) {levels : Fin 6 → V} (slice : ProperSlice top levels)
    {argument first second last : V} (argumentIn : argument ∈ value (types ladder top) (levels 3))
    (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0))
    (lastIn : last ∈ value (types ladder top) (levels 0)) :
    tripleObject ladder top levels first second last ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (tripleProjectionObject ladder top third levels argument) (levels 4) ↔
      orderedObject ladder top (levels 0) (levels 1) (levels 2) first (if third then last else second) ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 2) := by
  rw [tripleProjection_spec ladder top third slice argumentIn (triple_mem ladder top slice first second last)]
  constructor
  · rintro ⟨x,xIn,y,yIn,z,zIn,same,member⟩
    obtain ⟨rfl,rfl,rfl⟩ := triple_injective ladder top slice firstIn secondIn lastIn xIn yIn zIn same
    exact member
  · intro member
    exact ⟨first,firstIn,second,secondIn,last,lastIn,rfl,member⟩

theorem singletonImage_singleton {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {argument point : V} (argumentIn : argument ∈ value (types ladder top) (levels 1))
    (pointIn : point ∈ value (types ladder top) (levels 0)) :
    singletonObject (levels 0) point ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
          (singletonImageObject ladder top levels argument) (levels 1) ↔
      point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) argument (levels 0) := by
  rw [singletonImage_spec ladder top slice argumentIn
    (singleton_mem ladder top (slice.bounded 1) (slice.proper 0) (slice.increases 0) pointIn)]
  constructor
  · rintro ⟨x,_xIn,member,same⟩
    exact singletonObject_injective same ▸ member
  · intro member
    exact ⟨point,pointIn,member,rfl⟩

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
