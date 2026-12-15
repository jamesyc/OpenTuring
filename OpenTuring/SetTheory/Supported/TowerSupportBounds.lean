module
public import OpenTuring.SetTheory.Supported.TowerActions
public import OpenTuring.SetTheory.Supported.SupportBounds

/-! Common-support cardinal bounds for the actual recursively constructed
tower. The bound is the ladder value at the successor of the supporting
stage, independently of the final height used to build the tower. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem common_support_bound {height source support : V}
    (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0)
    (typed : source ⊆ value (types ladder top) height)
    (finite : InternallyFinite support) (supportType : support ⊆ tokens (pool ladder top) height)
    (supported : ∀ object ∈ source,
      ObjectSupport (pool ladder top) (books ladder top) height (maps ladder top height) object support) :
    source ≤# ladder.level (succ height) := by
  let ordinal := (top.succ.ordinal.of_mem heightIn).toOrdinal
  have stage := ordinary ladder top heightIn proper
  have smallClosed := ladder.closed ordinal
  have nextClosed := ladder.closed ordinal.succ
  have nextIndex : height ∈ ladder.level (succ height) :=
    ladder.level_subset (le_of_lt (Ordinal.lt_succ ordinal)) _ (ladder.index_self ordinal)
  apply common_support_cardLE (ladder.closed top) (index_in_pool ladder top heightIn) ordinal.ordinal
    smallClosed (ladder.index_self ordinal) (ladder.level_subset (index_le top heightIn))
    nextClosed (ladder.level_in_next (le_refl ordinal)) ?_ ?_ (lower_decoding ladder top heightIn)
    (lower_actions ladder top heightIn).permutations ?_ (group_action ladder top heightIn proper)
    (fun object member => (stage.supported object member).1.1) typed finite supportType supported
  · intro object member
    have formed := (stage.supported object member).1.1
    by_cases empty : kpair.π₂ object = ∅
    · rw [formed.2.1 empty]
      exact nextClosed.natural zero_mem_ω
    · exact nextClosed.transitive.transitive _ nextIndex _ (formed.2.2 empty).1
  · intro beta below betaProper code codeIn
    have betaIn := top.succ.ordinal.toIsTransitive.transitive _ heightIn _ below
    exact ladder.next_level_subset
      (show (top.succ.ordinal.of_mem betaIn).toOrdinal < ordinal from below) _
      (codes_subset ladder top betaIn code codeIn)
  · intro graph graphIn
    exact lowerFamilies_decoderMaps (ladder.closed top) (index_in_pool ladder top heightIn) ordinal.ordinal
      (raw_decoder ladder top)
      (fun beta below proper => (lower_ordinary ladder top heightIn beta below proper).decoder_maps) graphIn

end OpenTuring.SetTheory.Supported.Tower
