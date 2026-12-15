module
public import OpenTuring.SetTheory.Supported.FreshCopies
public import OpenTuring.SetTheory.Supported.Amalgamation
public import OpenTuring.SetTheory.Actions.FreshImages

/-! Two actual fresh copies give the separated configuration used to
intersect stabilizers.  Every set in the argument is a represented host set. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure SupportCopies (pool books level A B graph first second : V) : Prop where
  first_auto : Automorphism pool books level first
  first_fixed : Fixes first B
  second_auto : Automorphism pool books level second
  second_fixed : Fixes second (image first A)
  overlap : image second B ∩ (A ∪ image graph A) = A ∩ B
  separated : ∀ point ∈ image second B, point ∉ A ∩ B →
    ∀ other ∈ A ∪ image graph A, other ∉ A ∩ B →
      ¬TokenIncidence point other ∧ ¬TokenIncidence other point

theorem support_copies_exists {order : DefinableGlobalWellOrder V}
    {pool books level A B graph : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (aClosed : ClosedTokens pool books level A) (bClosed : ClosedTokens pool books level B)
    (aFinite : InternallyFinite A) (bFinite : InternallyFinite B)
    (auto : Automorphism pool books level graph) :
    ∃ first second, SupportCopies pool books level A B graph first second := by
  let outside := A ∪ image graph A
  have outsideClosed : ClosedTokens pool books level outside := aClosed.union (auto.image_closed aClosed)
  have outsideFinite : InternallyFinite outside := aFinite.union (auto.image_finite aFinite aClosed.1)
  have outsideIn : outside ∈ pool := closed.finite outsideFinite
    (fun token member => (outsideClosed.1 token member).in_closedPool closed)
  obtain ⟨first, firstIn, firstFixed, firstFree⟩ := fresh_copy_exists closed index bClosed bFinite
    aFinite aClosed.1 outsideIn outsideClosed.1
  let firstAuto := (mem_automorphisms pool books level first).mp firstIn
  let middle := image first A
  have middleClosed : ClosedTokens pool books level middle := firstAuto.image_closed aClosed
  have middleFinite : InternallyFinite middle := firstAuto.image_finite aFinite aClosed.1
  have firstOverlap : middle ∩ outside = A ∩ B := fresh_image_inter firstAuto.permutation firstFixed
    (fun point member => mem_union_iff.mpr (.inl (mem_inter_iff.mp member).1))
    (fun point pointIn notBase target entry => (firstFree point pointIn notBase target entry).1)
  have middleBase : middle ∩ B = A ∩ B := firstFixed.image_inter firstAuto.permutation
  have baseMiddle : B ∩ middle = A ∩ B := by
    rw [inter_comm]
    exact middleBase
  obtain ⟨second, secondIn, secondFixed, secondFree⟩ := fresh_copy_exists closed index middleClosed middleFinite
    bFinite bClosed.1 outsideIn outsideClosed.1
  let secondAuto := (mem_automorphisms pool books level second).mp secondIn
  have secondOverlap : image second B ∩ outside = A ∩ B := by
    have actual := fresh_image_inter secondAuto.permutation secondFixed
      (fun point member => mem_union_iff.mpr (.inl (mem_inter_iff.mp (baseMiddle ▸ member)).1))
      (fun point pointIn notBase target entry => (secondFree point pointIn notBase target entry).1)
    exact actual.trans baseMiddle
  refine ⟨first, second, firstAuto, firstFixed, secondAuto, secondFixed, secondOverlap, ?_⟩
  intro point pointIn notCommon other otherIn otherNotCommon
  obtain ⟨original, originalIn, edge⟩ := mem_relationImage.mp pointIn
  have originalNew : original ∉ middle := by
    intro old
    let _ := secondAuto.function
    have same : original = point := IsFunction.unique (secondFixed original old) edge
    exact notCommon (same ▸ (baseMiddle ▸ mem_inter_iff.mpr ⟨originalIn, old⟩))
  have otherNew : other ∉ middle := by
    intro old
    exact otherNotCommon (firstOverlap ▸ mem_inter_iff.mpr ⟨old, otherIn⟩)
  exact (secondFree original originalIn originalNew point edge).2 other otherIn otherNew

end OpenTuring.SetTheory.Supported
