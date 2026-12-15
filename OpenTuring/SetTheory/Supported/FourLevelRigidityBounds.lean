module
public import OpenTuring.SetTheory.Supported.FourLevelFrames

/-! A rigid four-level frame gives an actual represented injection of
its whole member set into the next ladder level. The bound is obtained
from the common support selected for the actual set object. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem Valid.cardLE_of_rigid {context : V} (valid : Valid ladder top context)
    (rigid : ∀ object ∈ members ladder top context,
      Supports (automorphisms (pool ladder top) (books ladder top) (height context))
        (fun graph => memberAction ladder top context graph object = object) (base ladder top context)) :
    members ladder top context ≤# ladder.level (succ (height context)) := by
  exact chain_initial_common_support_bound ladder top valid.chain (n := 3) (subset_refl _)
    valid.bounded valid.proper (valid.members_typed ladder top)
    (valid.base_spec ladder top).2.1
    (fun token member => (mem_tokens _ _ _).mpr ((valid.base_spec ladder top).1.1 token member)) rigid

theorem Valid.cardLE_of_marked {context frame marker : V} (valid : Valid ladder top context)
    (frameClosed : ClosedTokens (pool ladder top) (books ladder top) (height context) frame)
    (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ object ∈ members ladder top context, ∃ marked,
      ClosedTokens (pool ladder top) (books ladder top) (height context) marked ∧ InternallyFinite marked ∧
      (∀ token ∈ marked, marker ∈ tokenPath token) ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (height context))
        (fun graph => memberAction ladder top context graph object = object) (frame ∪ marked))
    (absent : marker ∉ paths ladder top context) :
    members ladder top context ≤# ladder.level (succ (height context)) :=
  valid.cardLE_of_rigid ladder top
    (valid.rigid_all ladder top frameClosed frameFinite markedSupports absent)

end OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
