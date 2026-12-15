module
public import OpenTuring.SetTheory.Supported.TypedOperationLaws
public import OpenTuring.SetTheory.Supported.TypedStageActions

/-! Equivariance of the concrete primitive operations under the actual
tower action graphs. The proof uses preservation of adjacent membership
and uniqueness of an object with a specified lower extension. It does not
require the host well-order used to select objects to be invariant. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

private theorem upper_proper {lower upper : V} (below : lower ∈ upper) : upper ≠ 0 :=
  fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)

theorem lowerAction_permutation {lower upper graph : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper) :
    Permutation (value (types ladder top) lower)
      (value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) := by
  have lowerIn := top.succ.ordinal.toIsTransitive.transitive _ upperIn _ below
  have derivativeIn := (mem_automorphisms ..).mpr (((mem_automorphisms ..).mp graphIn).derivative
    (ladder.closed top) (index_in_pool ladder top upperIn) (top.succ.ordinal.of_mem upperIn) below)
  exact (ordinary ladder top lowerIn lowerProper).action.permutations _ derivativeIn

theorem adjacent_action_membership {lower upper graph x y x' y' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (lowerEdge : (⟨x,x'⟩ₖ : V) ∈
      value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph))
    (upperEdge : (⟨y,y'⟩ₖ : V) ∈ value (value (actions ladder top) upper) graph) :
    x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) y lower ↔
      x' ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) y' lower :=
  (ordinary ladder top upperIn (upper_proper below)).adjacent_membership_image
    (ladder.closed top) (index_in_pool ladder top upperIn) (top.succ.ordinal.of_mem upperIn)
    (raw_decoder ladder top) (lower_decoding ladder top upperIn) (lower_ordinary ladder top upperIn)
    below lowerProper graphIn lowerEdge upperEdge

/-- A typed candidate which has exactly the transported extension is the
actual image under the represented upper action. -/
theorem action_entry_of_membership {lower upper graph first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper)
    (preserves : ∀ x x',
      (⟨x,x'⟩ₖ : V) ∈
        value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph) →
      (x ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ↔
        x' ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower)) :
    (⟨first,second⟩ₖ : V) ∈ value (value (actions ladder top) upper) graph := by
  have upperPerm := (ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn
  have lowerPerm := lowerAction_permutation ladder top upperIn lowerProper below graphIn
  obtain ⟨actual,actualIn,edge⟩ := exists_of_mem_function upperPerm.function _ firstIn
  have same : actual = second := by
    apply extensionality_on ladder top upperIn (upper_proper below) below lowerProper actualIn secondIn
    intro target targetIn
    obtain ⟨source,lowerEdge⟩ := mem_range_iff.mp (lowerPerm.onto.symm ▸ targetIn)
    exact (adjacent_action_membership ladder top upperIn lowerProper below graphIn lowerEdge edge).symm.trans
      (preserves source target lowerEdge)
  exact same ▸ edge

theorem unordered_action_entry {lower upper graph first second first' second' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstEdge : (⟨first,first'⟩ₖ : V) ∈
      value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph))
    (secondEdge : (⟨second,second'⟩ₖ : V) ∈
      value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) :
    (⟨unorderedObject ladder top lower upper first second,
      unorderedObject ladder top lower upper first' second'⟩ₖ : V) ∈
        value (value (actions ladder top) upper) graph := by
  have lowerPerm := lowerAction_permutation ladder top upperIn lowerProper below graphIn
  have firstType := mem_of_mem_functions lowerPerm.function firstEdge
  have secondType := mem_of_mem_functions lowerPerm.function secondEdge
  let _ := IsFunction.of_mem lowerPerm.function
  apply action_entry_of_membership ladder top upperIn lowerProper below graphIn
    (unordered_mem ladder top upperIn (upper_proper below) first second)
    (unordered_mem ladder top upperIn (upper_proper below) first' second')
  intro x x' edge
  rw [unordered_extension ladder top upperIn lowerProper below firstType.1 secondType.1,
    unordered_extension ladder top upperIn lowerProper below firstType.2 secondType.2]
  simp only [mem_insert,mem_singleton_iff]
  have equality {a a' : V}
      (other : (⟨a,a'⟩ₖ : V) ∈
        value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) :
      x = a ↔ x' = a' := by
    constructor
    · intro same
      subst a
      exact IsFunction.unique edge other
    · intro same
      subst a'
      exact lowerPerm.injective _ _ _ edge other
  exact or_congr (equality firstEdge) (equality secondEdge)

theorem intersection_action_entry {lower upper graph first second first' second' : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstEdge : (⟨first,first'⟩ₖ : V) ∈ value (value (actions ladder top) upper) graph)
    (secondEdge : (⟨second,second'⟩ₖ : V) ∈ value (value (actions ladder top) upper) graph) :
    (⟨intersectionObject ladder top lower upper first second,
      intersectionObject ladder top lower upper first' second'⟩ₖ : V) ∈
        value (value (actions ladder top) upper) graph := by
  have upperPerm := (ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn
  have firstType := mem_of_mem_functions upperPerm.function firstEdge
  have secondType := mem_of_mem_functions upperPerm.function secondEdge
  apply action_entry_of_membership ladder top upperIn lowerProper below graphIn
    (intersection_mem ladder top upperIn (upper_proper below) first second)
    (intersection_mem ladder top upperIn (upper_proper below) first' second')
  intro x x' edge
  rw [intersection_extension ladder top upperIn lowerProper below firstType.1 secondType.1,
    intersection_extension ladder top upperIn lowerProper below firstType.2 secondType.2,
    mem_inter_iff,mem_inter_iff]
  exact and_congr
    (adjacent_action_membership ladder top upperIn lowerProper below graphIn edge firstEdge)
    (adjacent_action_membership ladder top upperIn lowerProper below graphIn edge secondEdge)

theorem complement_action_entry {lower upper graph object target : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (objectEdge : (⟨object,target⟩ₖ : V) ∈ value (value (actions ladder top) upper) graph) :
    (⟨complementObject ladder top lower upper object,
      complementObject ladder top lower upper target⟩ₖ : V) ∈
        value (value (actions ladder top) upper) graph := by
  have upperPerm := (ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn
  have lowerPerm := lowerAction_permutation ladder top upperIn lowerProper below graphIn
  have objectType := mem_of_mem_functions upperPerm.function objectEdge
  apply action_entry_of_membership ladder top upperIn lowerProper below graphIn
    (complement_mem ladder top upperIn (upper_proper below) object)
    (complement_mem ladder top upperIn (upper_proper below) target)
  intro x x' edge
  have pointType := mem_of_mem_functions lowerPerm.function edge
  rw [complement_extension ladder top upperIn lowerProper below objectType.1,
    complement_extension ladder top upperIn lowerProper below objectType.2,mem_sdiff_iff,mem_sdiff_iff]
  simp only [pointType.1,pointType.2,true_and]
  exact not_congr (adjacent_action_membership ladder top upperIn lowerProper below graphIn edge objectEdge)

theorem singleton_action_value {lower upper graph object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (inside : object ∈ value (types ladder top) lower) :
    value (value (value (actions ladder top) upper) graph) (singletonObject lower object) =
      singletonObject lower
        (value (value (value (actions ladder top) lower)
          (derivative (pool ladder top) lower upper graph)) object) := by
  have lowerPerm := lowerAction_permutation ladder top upperIn lowerProper below graphIn
  let _ := IsFunction.of_mem ((ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn).function
  exact value_of_entry (singleton_action_entry ladder top upperIn lowerProper below graphIn inside
    (function_value_entry lowerPerm.function inside))

theorem unordered_action_value {lower upper graph first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    value (value (value (actions ladder top) upper) graph) (unorderedObject ladder top lower upper first second) =
      unorderedObject ladder top lower upper
        (value (value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) first)
        (value (value (value (actions ladder top) lower) (derivative (pool ladder top) lower upper graph)) second) := by
  have lowerPerm := lowerAction_permutation ladder top upperIn lowerProper below graphIn
  let _ := IsFunction.of_mem ((ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn).function
  exact value_of_entry (unordered_action_entry ladder top upperIn lowerProper below graphIn
    (function_value_entry lowerPerm.function firstIn) (function_value_entry lowerPerm.function secondIn))

theorem intersection_action_value {lower upper graph first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    value (value (value (actions ladder top) upper) graph) (intersectionObject ladder top lower upper first second) =
      intersectionObject ladder top lower upper
        (value (value (value (actions ladder top) upper) graph) first)
        (value (value (value (actions ladder top) upper) graph) second) := by
  have upperPerm := (ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn
  let _ := IsFunction.of_mem upperPerm.function
  exact value_of_entry (intersection_action_entry ladder top upperIn lowerProper below graphIn
    (function_value_entry upperPerm.function firstIn) (function_value_entry upperPerm.function secondIn))

theorem complement_action_value {lower upper graph object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) upper)
    (inside : object ∈ value (types ladder top) upper) :
    value (value (value (actions ladder top) upper) graph) (complementObject ladder top lower upper object) =
      complementObject ladder top lower upper (value (value (value (actions ladder top) upper) graph) object) := by
  have upperPerm := (ordinary ladder top upperIn (upper_proper below)).action.permutations graph graphIn
  let _ := IsFunction.of_mem upperPerm.function
  exact value_of_entry (complement_action_entry ladder top upperIn lowerProper below graphIn
    (function_value_entry upperPerm.function inside))

end OpenTuring.SetTheory.Supported.Tower.TypedOperations
