module
public import OpenTuring.SetTheory.Supported.RelationGraphSupports
public import OpenTuring.SetTheory.Supported.TowerChainMembership

/-! Graph support transfer restricted to actual source and target sets.
The represented graph may have other entries: the uniqueness condition
is imposed only on the named extensions, as for a restricted injection. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

def RestrictedSingletonGraphEdge (levels : Fin 5 → V)
    (graph sources targets source target : V) : Prop :=
  source ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) sources (levels 1) ∧
  target ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) targets (levels 0) ∧
  SingletonGraphEdge ladder top levels graph source target

theorem restricted_singleton_graph_edge_preserved
    {levels count frame graph sources targets : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin 5 → V) (available : ∀ i, indices i ∈ succ count)
    (bounded : ∀ i, znth levels (indices i) ∈ succ (top : V))
    (proper : ∀ i, znth levels (indices i) ≠ 0)
    (adjacent : ∀ i : Fin 4, indices i.castSucc = succ (indices i.succ))
    (graphIn : graph ∈ value (types ladder top) (znth levels (indices 4)))
    (sourcesIn : sources ∈ value (types ladder top) (znth levels (indices 2)))
    (targetsIn : targets ∈ value (types ladder top) (znth levels (indices 1)))
    (graphSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 4) moving graph = graph) frame)
    (sourcesSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 2) moving sources = sources) frame)
    (targetsSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 1) moving targets = targets) frame) :
    ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0),
      Fixes moving frame → ∀ source target,
      RestrictedSingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph sources targets source target →
      RestrictedSingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph sources targets
        (chainAction ladder top levels (indices 1) moving source)
        (chainAction ladder top levels (indices 0) moving target) := by
  have below : ∀ i : Fin 4, znth levels (indices i.castSucc) ∈ znth levels (indices i.succ) := by
    intro i
    rw [adjacent i]
    exact chain.descends _ (chain.index_previous (adjacent i ▸ available i.castSucc))
  have below0 : znth levels (indices 0) ∈ znth levels (indices 1) := by simpa using below (0 : Fin 4)
  have below1 : znth levels (indices 1) ∈ znth levels (indices 2) := by simpa using below (1 : Fin 4)
  have adjacent0 : indices 0 = succ (indices 1) := by simpa using adjacent (0 : Fin 4)
  have adjacent1 : indices 1 = succ (indices 2) := by simpa using adjacent (1 : Fin 4)
  intro moving movingIn fixed source target related
  have sourceType := extension_typed ladder top (bounded 2) (proper 2) (proper 1) below1
    sourcesIn source related.1
  have targetType := extension_typed ladder top (bounded 1) (proper 1) (proper 0) below0
    targetsIn target related.2.1
  refine ⟨chain_supported_members ladder top chain (available 1) (available 2) adjacent1
      (bounded 1) (bounded 2) (proper 1) (proper 2) sourcesIn sourcesSupport
      moving movingIn fixed source related.1,
    chain_supported_members ladder top chain (available 0) (available 1) adjacent0
      (bounded 0) (bounded 1) (proper 0) (proper 1) targetsIn targetsSupport
      moving movingIn fixed target related.2.1, ?_⟩
  have moved := (singleton_graph_edge_image ladder top chain indices available bounded proper adjacent
    movingIn graphIn sourceType targetType).mp related.2.2
  rw [graphSupport moving movingIn fixed] at moved
  exact moved

theorem restricted_singleton_graph_unique_preimage_support
    {levels count frame support graph sources targets source target : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin 5 → V) (available : ∀ i, indices i ∈ succ count)
    (bounded : ∀ i, znth levels (indices i) ∈ succ (top : V))
    (proper : ∀ i, znth levels (indices i) ≠ 0)
    (adjacent : ∀ i : Fin 4, indices i.castSucc = succ (indices i.succ))
    (graphIn : graph ∈ value (types ladder top) (znth levels (indices 4)))
    (sourcesIn : sources ∈ value (types ladder top) (znth levels (indices 2)))
    (targetsIn : targets ∈ value (types ladder top) (znth levels (indices 1)))
    (graphSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 4) moving graph = graph) frame)
    (sourcesSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 2) moving sources = sources) frame)
    (targetsSupport : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 1) moving targets = targets) frame)
    (edge : RestrictedSingletonGraphEdge ladder top
      (fun i => znth levels (indices i)) graph sources targets source target)
    (unique : ∀ first second partner,
      RestrictedSingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph sources targets first partner →
      RestrictedSingletonGraphEdge ladder top (fun i => znth levels (indices i)) graph sources targets second partner →
        first = second)
    (partner : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 0) moving target = target) support) :
    Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun moving => chainAction ladder top levels (indices 1) moving source = source) (frame ∪ support) :=
  supports_unique_preimage_union partner edge unique
    (restricted_singleton_graph_edge_preserved ladder top chain indices available bounded proper adjacent
      graphIn sourcesIn targetsIn graphSupport sourcesSupport targetsSupport)

end OpenTuring.SetTheory.Supported.Tower
