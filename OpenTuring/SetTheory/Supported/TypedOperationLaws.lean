module
public import OpenTuring.SetTheory.Supported.TypedOperationGraphs

/-! Algebraic laws for actual tower operations, obtained from their
proved extensions and the tower's bounded extensionality theorem. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

private theorem upper_proper {lower upper : V} (below : lower ∈ upper) : upper ≠ 0 :=
  fun empty => not_mem_empty (by simpa only [empty,zero_def] using below)

theorem unordered_symm {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    unorderedObject ladder top lower upper first second = unorderedObject ladder top lower upper second first := by
  apply extensionality ladder top upperIn (upper_proper below) below lowerProper
    (unordered_mem ladder top upperIn (upper_proper below) first second)
    (unordered_mem ladder top upperIn (upper_proper below) second first)
  rw [unordered_extension ladder top upperIn lowerProper below firstIn secondIn,
    unordered_extension ladder top upperIn lowerProper below secondIn firstIn]
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_insert,mem_singleton_iff,or_comm]

theorem unordered_self {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (inside : object ∈ value (types ladder top) lower) :
    unorderedObject ladder top lower upper object object = singletonObject lower object := by
  apply extensionality ladder top upperIn (upper_proper below) below lowerProper
    (unordered_mem ladder top upperIn (upper_proper below) object object)
    (singleton_mem ladder top upperIn lowerProper below inside)
  rw [unordered_extension ladder top upperIn lowerProper below inside inside,singletonObject_extension]
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_insert,mem_singleton_iff,or_self]

theorem intersection_comm {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    intersectionObject ladder top lower upper first second =
      intersectionObject ladder top lower upper second first := by
  apply extensionality ladder top upperIn (upper_proper below) below lowerProper
    (intersection_mem ladder top upperIn (upper_proper below) first second)
    (intersection_mem ladder top upperIn (upper_proper below) second first)
  rw [intersection_extension ladder top upperIn lowerProper below firstIn secondIn,
    intersection_extension ladder top upperIn lowerProper below secondIn firstIn]
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_inter_iff,and_comm]

theorem intersection_self {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (inside : object ∈ value (types ladder top) upper) :
    intersectionObject ladder top lower upper object object = object := by
  apply extensionality ladder top upperIn (upper_proper below) below lowerProper
    (intersection_mem ladder top upperIn (upper_proper below) object object) inside
  rw [intersection_extension ladder top upperIn lowerProper below inside inside]
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_inter_iff,and_self]

theorem complement_involutive {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (inside : object ∈ value (types ladder top) upper) :
    complementObject ladder top lower upper (complementObject ladder top lower upper object) = object := by
  classical
  have complementIn := complement_mem (lower := lower) ladder top upperIn (upper_proper below) object
  apply extensionality_on ladder top upperIn (upper_proper below) below lowerProper
    (complement_mem ladder top upperIn (upper_proper below) _) inside
  intro point pointIn
  rw [complement_extension ladder top upperIn lowerProper below complementIn,mem_sdiff_iff,
    complement_extension ladder top upperIn lowerProper below inside,mem_sdiff_iff]
  simp only [pointIn,true_and,not_not]

end OpenTuring.SetTheory.Supported.Tower.TypedOperations
