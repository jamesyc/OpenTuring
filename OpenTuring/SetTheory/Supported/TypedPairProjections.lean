module
public import OpenTuring.SetTheory.Supported.TypedRelationsSlices

/-! Total bounded projections of typed ordered pairs. Both projections
select inside the actual lower stage and return its least object when the
input has no suitable pair representation. Their readback laws use the
proved injectivity of the supported ordered-pair construction. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def projectionDomain (context : V) : V := value (types ladder top) (kpair.π₁ context)

noncomputable def projectionPair (left : Bool) (context candidate other : V) : V :=
  orderedObject ladder top (kpair.π₁ context) (kpair.π₁ (kpair.π₂ context))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ context)))
    (if left then candidate else other) (if left then other else candidate)

def projectionCondition (left : Bool) (context candidate : V) : Prop :=
  ∃ other ∈ projectionDomain ladder top context,
    projectionPair ladder top left context candidate other = kpair.π₂ (kpair.π₂ (kpair.π₂ context))

theorem projectionDomain_defined : ℒₛₑₜ-function₁[V] (projectionDomain ladder top) := by
  unfold projectionDomain
  definability

theorem projectionPair_defined (left : Bool) :
    ℒₛₑₜ-function₃[V] (projectionPair ladder top left) := by
  unfold projectionPair
  apply Language.DefinableFunction₅.comp (hF := ordered_uniform_defined ladder top)
  · definability
  · definability
  · definability
  · cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> definability
  · cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> definability

theorem projectionCondition_defined (left : Bool) :
    ℒₛₑₜ-relation[V] (projectionCondition ladder top left) := by
  let _ := projectionDomain_defined ladder top
  let _ := projectionPair_defined ladder top left
  unfold projectionCondition
  definability

noncomputable def pairProjection (left : Bool) (lower middle upper object : V) : V :=
  order.pick (projectionDomain ladder top) (projectionCondition ladder top left)
    (projectionDomain_defined ladder top) (projectionCondition_defined ladder top left)
    (⟨lower,⟨middle,⟨upper,object⟩ₖ⟩ₖ⟩ₖ : V)

theorem pairProjection_defined (left : Bool) :
    ℒₛₑₜ-function₄[V] (pairProjection ladder top left) := by
  let _ := order.pick_defined (projectionDomain_defined ladder top) (projectionCondition_defined ladder top left)
  unfold pairProjection
  definability

theorem pairProjection_mem (left : Bool) {lower : V}
    (lowerIn : lower ∈ succ (top : V)) (proper : lower ≠ 0) (middle upper object : V) :
    pairProjection ladder top left lower middle upper object ∈ value (types ladder top) lower := by
  have selected := order.pick_mem (projectionDomain_defined ladder top)
    (projectionCondition_defined ladder top left)
    (context := (⟨lower,⟨middle,⟨upper,object⟩ₖ⟩ₖ⟩ₖ : V))
    (by simpa only [projectionDomain,kpair.π₁_kpair] using
      (show ∃ x, x ∈ value (types ladder top) lower from
        ⟨emptyPreobject,empty_mem ladder top lowerIn proper⟩))
  simpa only [pairProjection,projectionDomain,kpair.π₁_kpair] using selected

theorem pairProjection_first {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {first second : V} (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0)) :
    pairProjection ladder top true (levels 0) (levels 1) (levels 2)
      (orderedObject ladder top (levels 0) (levels 1) (levels 2) first second) = first := by
  let object := orderedObject ladder top (levels 0) (levels 1) (levels 2) first second
  have selected := order.pick_spec (projectionDomain_defined ladder top)
    (projectionCondition_defined ladder top true)
    (context := (⟨levels 0,⟨levels 1,⟨levels 2,object⟩ₖ⟩ₖ⟩ₖ : V))
    (by
      simp only [projectionDomain,projectionCondition,projectionPair,kpair.π₁_kpair,kpair.π₂_kpair,ite_true]
      exact ⟨first,firstIn,second,secondIn,rfl⟩)
  simp only [projectionCondition,projectionDomain,projectionPair,kpair.π₁_kpair,kpair.π₂_kpair,ite_true] at selected
  change ∃ other ∈ value (types ladder top) (levels 0),
    orderedObject ladder top (levels 0) (levels 1) (levels 2)
      (pairProjection ladder top true (levels 0) (levels 1) (levels 2) object) other = object at selected
  obtain ⟨other,otherIn,same⟩ := selected
  exact (ordered_injective ladder top (slice.bounded 2) (slice.proper 0)
    (slice.below (show NextSort (0 : Fin 3) 1 from rfl))
    (slice.below (show NextSort (1 : Fin 3) 2 from rfl))
    (pairProjection_mem ladder top true (slice.bounded 0) (slice.proper 0) _ _ _) otherIn firstIn secondIn same).1

theorem pairProjection_second {levels : Fin 3 → V} (slice : ProperSlice top levels)
    {first second : V} (firstIn : first ∈ value (types ladder top) (levels 0))
    (secondIn : second ∈ value (types ladder top) (levels 0)) :
    pairProjection ladder top false (levels 0) (levels 1) (levels 2)
      (orderedObject ladder top (levels 0) (levels 1) (levels 2) first second) = second := by
  let object := orderedObject ladder top (levels 0) (levels 1) (levels 2) first second
  have selected := order.pick_spec (projectionDomain_defined ladder top)
    (projectionCondition_defined ladder top false)
    (context := (⟨levels 0,⟨levels 1,⟨levels 2,object⟩ₖ⟩ₖ⟩ₖ : V))
    (by
      simp only [projectionDomain,projectionCondition,projectionPair,kpair.π₁_kpair,kpair.π₂_kpair,Bool.false_eq_true,ite_false]
      exact ⟨second,secondIn,first,firstIn,rfl⟩)
  simp only [projectionCondition,projectionDomain,projectionPair,kpair.π₁_kpair,kpair.π₂_kpair,Bool.false_eq_true,ite_false] at selected
  change ∃ other ∈ value (types ladder top) (levels 0),
    orderedObject ladder top (levels 0) (levels 1) (levels 2) other
      (pairProjection ladder top false (levels 0) (levels 1) (levels 2) object) = object at selected
  obtain ⟨other,otherIn,same⟩ := selected
  exact (ordered_injective ladder top (slice.bounded 2) (slice.proper 0)
    (slice.below (show NextSort (0 : Fin 3) 1 from rfl))
    (slice.below (show NextSort (1 : Fin 3) 2 from rfl))
    otherIn (pairProjection_mem ladder top false (slice.bounded 0) (slice.proper 0) _ _ _) firstIn secondIn same).2

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
