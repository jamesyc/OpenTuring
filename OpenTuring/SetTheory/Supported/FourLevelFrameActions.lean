module
public import OpenTuring.SetTheory.Supported.FiniteChainVectors

/-! Pointwise fixation for the actual four-level frame action. This
identifies the selected support's descending-chain action with the
represented action graph on the corresponding ascending sort vector. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem height_encode_reverse (levels : Fin 4 → V) (object : V) :
    height (encode (fun i => levels i.rev) object) = levels 3 := by
  unfold height
  rw [levels_encode]
  exact vector_level_read (fun i : Fin 4 => levels i.rev) 0

theorem members_encode_reverse (levels : Fin 4 → V) (object : V) :
    members ladder top (encode (fun i => levels i.rev) object) =
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object (levels 0) := by
  unfold members
  rw [levels_encode,object_encode]
  have read := vector_level_read (fun i : Fin 4 => levels i.rev) 3
  exact congrArg (objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object) read

theorem memberAction_encode_reverse (levels : Fin 4 → V) (object graph member : V) :
    memberAction ladder top (encode (fun i => levels i.rev) object) graph member =
      preobjectAct (maps ladder top (levels 0)) (chainTokenMaps (pool ladder top) levels graph 0) member := by
  unfold memberAction
  rw [levels_encode]
  exact chainAction_reverse_vector ladder top levels graph member 0

theorem Valid.members_fixed {levels : Fin 4 → V} {object support : V}
    (valid : Valid ladder top (encode (fun i => levels i.rev) object))
    (supported : ∀ member ∈ members ladder top (encode (fun i => levels i.rev) object),
      Supports (automorphisms (pool ladder top) (books ladder top)
        (height (encode (fun i => levels i.rev) object)))
        (fun graph => memberAction ladder top (encode (fun i => levels i.rev) object) graph member = member) support)
    {graph : V} (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) (levels 3))
    (fixed : Fixes graph support) :
    Fixes (chainObjectMaps ladder top levels graph 0)
      (members ladder top (encode (fun i => levels i.rev) object)) := by
  have zeroRead : znth (kpair.π₁ (encode (fun i => levels i.rev) object)) 0 = levels 3 :=
    height_encode_reverse levels object
  have lastRead : znth (kpair.π₁ (encode (fun i => levels i.rev) object)) 3 = levels 0 := by
    rw [levels_encode]
    exact vector_level_read (fun i : Fin 4 => levels i.rev) 3
  intro member memberIn
  have entry := chain_action_entry_at ladder top valid.chain (mem_succ_self (3 : V))
    (valid.bounded 3 (mem_succ_self (3 : V))) (valid.proper 3 (mem_succ_self (3 : V)))
    (zeroRead.symm ▸ graphIn) (valid.members_typed ladder top member memberIn)
  have actionFix := supported member memberIn graph
    (by simpa only [height_encode_reverse] using graphIn) fixed
  change memberAction ladder top (encode (fun i => levels i.rev) object) graph member = member at actionFix
  change (⟨member,memberAction ladder top (encode (fun i => levels i.rev) object) graph member⟩ₖ : V) ∈ _ at entry
  rw [actionFix,lastRead,levels_encode] at entry
  have derivativeRead : chainTokenMaps (pool ladder top) levels graph 0 =
      derivativeChain (pool ladder top) (vecToSeq (fun i => levels i.rev)) graph (3 : V) :=
    chainTokenMaps_reverse_vector (pool ladder top) levels graph (0 : Fin 4)
  rw [←derivativeRead] at entry
  exact entry

end OpenTuring.SetTheory.Supported.Tower.FourLevelFrame
