module
public import OpenTuring.SetTheory.Supported.TypedRelationsSlices
public import OpenTuring.SetTheory.Order.CanonicalMatching

/-! Full mixed graphs between two proper tower stages. The source and
target are actual host sets, matched by their canonical enumerations. A
single finite support fixing every source and target element gives an
object representing all matched pairs by symmetric comprehension. The
construction is independent of a term language or a numerical cutoff. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open CanonicalEnumeration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def mixedPoint (levels : Fin 5 → V) (source target point : V) : V :=
  orderedObject ladder top (levels 1) (levels 2) (levels 3) point
    (singletonObject (levels 0) (matchValue order source target point))

theorem mixedPoint_at_defined (levels : Fin 5 → V) (source target : V) :
    ℒₛₑₜ-function₁[V] (mixedPoint ladder top levels source target) := by
  unfold mixedPoint
  apply Language.DefinableFunction₂.comp (hF := ordered_defined ladder top _ _ _)
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction₁.comp (hF := singletonObject_at_defined _)
      (matchValue_at_defined order source target)

noncomputable def mixedImage (levels : Fin 5 → V) (source target : V) : V :=
  repl (mixedPoint ladder top levels source target) (mixedPoint_at_defined ladder top levels source target) source

theorem mem_mixedImage {levels : Fin 5 → V} {source target point : V} :
    point ∈ mixedImage ladder top levels source target ↔
      ∃ first ∈ source, point = mixedPoint ladder top levels source target first := repl_spec _

theorem mixedImage_typed {levels : Fin 5 → V} (slice : ProperSlice top levels) (source target : V) :
    mixedImage ladder top levels source target ⊆ value (types ladder top) (levels 3) := by
  intro point inside
  obtain ⟨first,_,rfl⟩ := (mem_mixedImage ladder top).mp inside
  exact ordered_mem ladder top (slice.bounded 3) (slice.proper 3) _ _

theorem mixedImage_aligned {levels : Fin 5 → V} {source target first second : V}
    (firstIn : first ∈ source) (secondIn : second ∈ target)
    (aligned : index order source first = index order target second) :
    orderedObject ladder top (levels 1) (levels 2) (levels 3) first
      (singletonObject (levels 0) second) ∈ mixedImage ladder top levels source target := by
  apply (mem_mixedImage ladder top).mpr
  refine ⟨first,firstIn,?_⟩
  rw [mixedPoint,matchValue_of_index_eq order secondIn aligned]

theorem mixedImage_fixed {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target support : V}
    (sameDomain : domain order source = domain order target)
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (fixedSource : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 1) source)
    (fixedTarget : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 0) target)
    {moving : V} (movingIn : moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4))
    (fixed : Fixes moving support) :
    Fixes (chainObjectMaps ladder top levels moving 3) (mixedImage ladder top levels source target) := by
  let chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (slice.bounded i),top.succ.ordinal.of_mem (slice.bounded i),
      slice.proper i⟩,slice.increases⟩
  have auto := chain.token_maps (ladder.closed top) movingIn
  have derivative0 := chainTokenMaps_adjacent (pool ladder top) levels moving (0 : Fin 5) 1 rfl
  have derivative1 := chainTokenMaps_adjacent (pool ladder top) levels moving (1 : Fin 5) 2 rfl
  have derivative2 := chainTokenMaps_adjacent (pool ladder top) levels moving (2 : Fin 5) 3 rfl
  intro point inside
  obtain ⟨first,firstIn,rfl⟩ := (mem_mixedImage ladder top).mp inside
  have secondIn := matchValue_mem order sameDomain firstIn
  have singletonEdge := singleton_action_entry ladder top (slice.bounded 1) (slice.proper 0)
    (slice.below (show NextSort (0 : Fin 5) 1 from rfl)) (auto 1) (targetType _ secondIn)
    (by rw [← derivative0]; exact fixedTarget moving movingIn fixed _ secondIn)
  exact ordered_action_entry ladder top (slice.bounded 3) (slice.proper 1)
    (slice.below (show NextSort (1 : Fin 5) 2 from rfl))
    (slice.below (show NextSort (2 : Fin 5) 3 from rfl)) (auto 3)
    (by rw [← derivative2,← derivative1]; exact fixedSource moving movingIn fixed _ firstIn)
    (by rw [← derivative2,← derivative1]; exact singletonEdge)

theorem mixedImage_represented {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target support : V}
    (sameDomain : domain order source = domain order target)
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (finite : InternallyFinite support) (typed : support ⊆ tokens (pool ladder top) (levels 4))
    (fixedSource : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 1) source)
    (fixedTarget : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 0) target) :
    ∃ object ∈ value (types ladder top) (levels 4),
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 3) =
        mixedImage ladder top levels source target := by
  apply chain_comprehension ladder top levels slice.bounded slice.proper slice.increases (3 : Fin 4)
    (mixedImage_typed ladder top slice source target) finite typed
  intro moving movingIn fixed
  have chain : ProperTypeChain (pool ladder top) levels :=
    ⟨fun i => ⟨index_in_pool ladder top (slice.bounded i),top.succ.ordinal.of_mem (slice.bounded i),
      slice.proper i⟩,slice.increases⟩
  have perm := (ordinary ladder top (slice.bounded 3) (slice.proper 3)).action.permutations _
    (chain.token_maps (ladder.closed top) movingIn 3)
  exact (mixedImage_fixed ladder top slice sameDomain targetType fixedSource fixedTarget movingIn fixed).image_eq
    (IsFunction.of_mem perm.function)

noncomputable def mixedObject (levels : Fin 5 → V) (source target : V) : V :=
  extensionChoice order (pool ladder top) (books ladder top) (decoders ladder top)
    (value (types ladder top) (levels 4)) (levels 3) (mixedImage ladder top levels source target)

theorem mixedObject_mem {levels : Fin 5 → V} (slice : ProperSlice top levels) (source target : V) :
    mixedObject ladder top levels source target ∈ value (types ladder top) (levels 4) :=
  extensionChoice_mem order _ _ _ _ _ _
    ⟨emptyPreobject,empty_mem ladder top (slice.bounded 4) (slice.proper 4)⟩

theorem mixedObject_extension {levels : Fin 5 → V} (slice : ProperSlice top levels)
    {source target support : V}
    (sameDomain : domain order source = domain order target)
    (targetType : target ⊆ value (types ladder top) (levels 0))
    (finite : InternallyFinite support) (typed : support ⊆ tokens (pool ladder top) (levels 4))
    (fixedSource : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 1) source)
    (fixedTarget : ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (levels 4),
      Fixes moving support → Fixes (chainObjectMaps ladder top levels moving 0) target) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (mixedObject ladder top levels source target) (levels 3) = mixedImage ladder top levels source target :=
  extensionChoice_spec order _ _ _ _ _ _
    (mixedImage_represented ladder top slice sameDomain targetType finite typed fixedSource fixedTarget)

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
