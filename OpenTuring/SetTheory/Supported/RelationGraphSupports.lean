module
public import OpenTuring.SetTheory.Supported.RelationTransport
public import OpenTuring.SetTheory.Supported.TypedRelationsBasic

/-! Support transfer through an actual represented graph whose values are
singletons from the next lower sort. Preservation is proved from the
constructed singleton, ordered-pair, and adjacent membership actions.
Only the support of the selected graph itself is used. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

def SingletonGraphEdge (levels : Fin 5 → V) (graph source target : V) : Prop :=
  TypedRelations.orderedObject ladder top (levels 1) (levels 2) (levels 3)
    source (singletonObject (levels 0) target) ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) graph (levels 3)

theorem singleton_graph_edge_image {levels count moving graph source target : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin 5 → V) (available : ∀ i, indices i ∈ succ count)
    (bounded : ∀ i, znth levels (indices i) ∈ succ (top : V))
    (proper : ∀ i, znth levels (indices i) ≠ 0)
    (adjacent : ∀ i : Fin 4, indices i.castSucc = succ (indices i.succ))
    (movingIn : moving ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (graphIn : graph ∈ value (types ladder top) (znth levels (indices 4)))
    (sourceIn : source ∈ value (types ladder top) (znth levels (indices 1)))
    (targetIn : target ∈ value (types ladder top) (znth levels (indices 0))) :
    SingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph source target ↔
      SingletonGraphEdge ladder top (fun i => znth levels (indices i))
        (chainAction ladder top levels (indices 4) moving graph)
        (chainAction ladder top levels (indices 1) moving source)
        (chainAction ladder top levels (indices 0) moving target) := by
  let heights := fun i => znth levels (indices i)
  let tokenMaps := fun i => derivativeChain (pool ladder top) levels moving (indices i)
  have below : ∀ i : Fin 4, heights i.castSucc ∈ heights i.succ := by
    intro i
    change znth levels (indices i.castSucc) ∈ znth levels (indices i.succ)
    rw [adjacent i]
    exact chain.descends _ (chain.index_previous (adjacent i ▸ available i.castSucc))
  have tokenMapsIn : ∀ i, tokenMaps i ∈ automorphisms (pool ladder top) (books ladder top) (heights i) :=
    fun i => (mem_automorphisms ..).mpr
      (chain.derivative_automorphism (ladder.closed top) ((mem_automorphisms ..).mp movingIn)
        (indices i) (available i))
  have below0 : heights 0 ∈ heights 1 := by simpa using below (0 : Fin 4)
  have below1 : heights 1 ∈ heights 2 := by simpa using below (1 : Fin 4)
  have below2 : heights 2 ∈ heights 3 := by simpa using below (2 : Fin 4)
  have below3 : heights 3 ∈ heights 4 := by simpa using below (3 : Fin 4)
  have derivatives : ∀ i : Fin 4,
      tokenMaps i.castSucc = derivative (pool ladder top) (heights i.castSucc) (heights i.succ)
        (tokenMaps i.succ) := by
    intro i
    have natural : indices i.succ ∈ (ω : V) :=
      IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ (available i.succ)
    simp only [tokenMaps, heights, adjacent i, derivativeChain_succ _ _ _ natural]
  have derivative0 : tokenMaps 0 = derivative (pool ladder top) (heights 0) (heights 1) (tokenMaps 1) := by
    simpa using derivatives (0 : Fin 4)
  have derivative1 : tokenMaps 1 = derivative (pool ladder top) (heights 1) (heights 2) (tokenMaps 2) := by
    simpa using derivatives (1 : Fin 4)
  have derivative2 : tokenMaps 2 = derivative (pool ladder top) (heights 2) (heights 3) (tokenMaps 3) := by
    simpa using derivatives (2 : Fin 4)
  have derivative3 : tokenMaps 3 = derivative (pool ladder top) (heights 3) (heights 4) (tokenMaps 4) := by
    simpa using derivatives (3 : Fin 4)
  have sourceEdge := chain_action_entry_at ladder top chain (available 1)
    (bounded 1) (proper 1) movingIn sourceIn
  have targetEdge := chain_action_entry_at ladder top chain (available 0)
    (bounded 0) (proper 0) movingIn targetIn
  have graphEdge := chain_action_entry_at ladder top chain (available 4)
    (bounded 4) (proper 4) movingIn graphIn
  change (⟨source, chainAction ladder top levels (indices 1) moving source⟩ₖ : V) ∈
    value (value (actions ladder top) (heights 1)) (tokenMaps 1) at sourceEdge
  change (⟨target, chainAction ladder top levels (indices 0) moving target⟩ₖ : V) ∈
    value (value (actions ladder top) (heights 0)) (tokenMaps 0) at targetEdge
  have singletonEdge := singleton_action_entry ladder top (bounded 1) (proper 0) below0
    (tokenMapsIn 1) targetIn (by rw [← derivative0]; exact targetEdge)
  have orderedEdge := TypedRelations.ordered_action_entry ladder top (bounded 3) (proper 1)
    below1 below2 (tokenMapsIn 3)
    (by rw [← derivative2, ← derivative1]; exact sourceEdge)
    (by rw [← derivative2, ← derivative1]; exact singletonEdge)
  exact TypedOperations.adjacent_action_membership ladder top (bounded 4) (proper 3) below3
    (tokenMapsIn 4) (by rw [← derivative3]; exact orderedEdge) graphEdge

theorem singleton_graph_unique_preimage_support
    {levels count frame support graph source target : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin 5 → V) (available : ∀ i, indices i ∈ succ count)
    (bounded : ∀ i, znth levels (indices i) ∈ succ (top : V))
    (proper : ∀ i, znth levels (indices i) ≠ 0)
    (adjacent : ∀ i : Fin 4, indices i.castSucc = succ (indices i.succ))
    (graphIn : graph ∈ value (types ladder top) (znth levels (indices 4)))
    (graphSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 4) moving graph = graph) frame)
    (sourceIn : source ∈ value (types ladder top) (znth levels (indices 1)))
    (targetIn : target ∈ value (types ladder top) (znth levels (indices 0)))
    (edge : SingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph source target)
    (unique : ∀ first second partner,
      first ∈ value (types ladder top) (znth levels (indices 1)) →
      second ∈ value (types ladder top) (znth levels (indices 1)) →
      partner ∈ value (types ladder top) (znth levels (indices 0)) →
      SingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph first partner →
      SingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph second partner → first = second)
    (partner : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 0) moving target = target) support) :
    Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 1) moving source = source) (frame ∪ support) := by
  let relation (first second : V) : Prop :=
    first ∈ value (types ladder top) (znth levels (indices 1)) ∧
    second ∈ value (types ladder top) (znth levels (indices 0)) ∧
    SingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph first second
  apply supports_unique_preimage_union (relation := relation) partner ⟨sourceIn, targetIn, edge⟩
    (fun first second value one two => unique first second value one.1 two.1 one.2.1 one.2.2 two.2.2)
  intro moving movingIn fixed first second related
  refine ⟨(chain_group_action_at ladder top chain (available 1) (bounded 1) (proper 1)).preserves
      moving movingIn first related.1,
    (chain_group_action_at ladder top chain (available 0) (bounded 0) (proper 0)).preserves
      moving movingIn second related.2.1, ?_⟩
  have moved := (singleton_graph_edge_image ladder top chain indices available bounded proper adjacent
    movingIn graphIn related.1 related.2.1).mp related.2.2
  rw [graphSupport moving movingIn fixed] at moved
  exact moved

end OpenTuring.SetTheory.Supported.Tower
