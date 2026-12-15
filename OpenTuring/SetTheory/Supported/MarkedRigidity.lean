module
public import OpenTuring.SetTheory.Supported.LeastSupports
public import OpenTuring.SetTheory.Actions.GroupActions
public import OpenTuring.SetTheory.Actions.FixedImages

/-! The marker-elimination step of rigidity. Fresh copying and the proved
intersection theorem turn marked supports of all members into a common
support. The action may be an actual stage action or a derivative-chain
action; only its group laws enter this argument. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem marked_support_rigidity {order : DefinableGlobalWellOrder V}
    {pool books height members support frame own marker object : V}
    {domain : V → Prop} {act : V → V → V}
    (closed : ClosedPool order pool) (index : height ∈ pool)
    (action : GroupAction (tokens pool height) (automorphisms pool books height) domain act)
    (typed : ∀ member ∈ members, domain member)
    (supportClosed : ClosedTokens pool books height support) (supportFinite : InternallyFinite support)
    (setSupport : ∀ graph ∈ automorphisms pool books height, Fixes graph support →
      ∀ member ∈ members, act graph member ∈ members)
    (frameClosed : ClosedTokens pool books height frame) (frameFinite : InternallyFinite frame)
    (markedSupports : ∀ member ∈ members, ∃ marked,
      ClosedTokens pool books height marked ∧ InternallyFinite marked ∧
      (∀ token ∈ marked, marker ∈ tokenPath token) ∧
      Supports (automorphisms pool books height) (fun graph => act graph member = member) (frame ∪ marked))
    (member : object ∈ members)
    (ownClosed : ClosedTokens pool books height own) (ownFinite : InternallyFinite own)
    (ownSupport : Supports (automorphisms pool books height) (fun graph => act graph object = object) own)
    (unmarked : ∀ token ∈ own, marker ∉ tokenPath token) :
    Supports (automorphisms pool books height) (fun graph => act graph object = object) support := by
  have frameIn : frame ∈ pool := closed.finite frameFinite
    (fun token tokenIn => (frameClosed.1 token tokenIn).in_closedPool closed)
  obtain ⟨moving, movingIn, movingFixed, fresh⟩ := fresh_copy_exists closed index supportClosed supportFinite
    ownFinite ownClosed.1 frameIn frameClosed.1
  have auto := (mem_automorphisms ..).mp movingIn
  have group := automorphism_family closed index books
  have movedMember := setSupport moving movingIn movingFixed object member
  obtain ⟨marked, markedClosed, markedFinite, markedPaths, markedSupport⟩ := markedSupports _ movedMember
  have ownTyped : own ⊆ tokens pool height := fun token inside => (mem_tokens ..).mpr (ownClosed.1 token inside)
  have supportTyped : support ⊆ tokens pool height := fun token inside => (mem_tokens ..).mpr (supportClosed.1 token inside)
  have transported := action.transport_support group (typed object member) ownSupport ownTyped movingIn
  have common := supports_inter closed index (action.stabilizer group (typed _ movedMember))
    (auto.image_closed ownClosed) (frameClosed.union markedClosed)
    (auto.image_finite ownFinite ownClosed.1) (frameFinite.union markedFinite) transported markedSupport
  have included : image moving own ∩ (frame ∪ marked) ⊆ support := by
    intro token tokenIn
    obtain ⟨imageIn, otherIn⟩ := mem_inter_iff.mp tokenIn
    obtain ⟨original, originalIn, edge⟩ := mem_relationImage.mp imageIn
    rcases mem_union_iff.mp otherIn with frameIn | markedIn
    · by_cases originalFixed : original ∈ support
      · let _ := auto.function
        have same : token = original := IsFunction.unique edge (movingFixed original originalFixed)
        exact same.symm ▸ originalFixed
      · exact ((fresh original originalIn originalFixed token edge).1 frameIn).elim
    · exact (unmarked original originalIn ((auto.paths edge).symm ▸ markedPaths token markedIn)).elim
  have movedSupported := common.mono included
  have restored := action.transport_support group (typed _ movedMember) movedSupported supportTyped
    (group.reverse_mem moving movingIn)
  have inverseFixed : Fixes (reverseGraph moving) support :=
    fun token tokenIn => reverseGraph_entry.mpr (movingFixed token tokenIn)
  rw [action.reverse_apply group movingIn (typed object member),
    Fixes.image_eq auto.reverse.function inverseFixed] at restored
  exact restored

end OpenTuring.SetTheory.Supported
