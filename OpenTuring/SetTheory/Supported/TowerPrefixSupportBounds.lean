module
public import OpenTuring.SetTheory.Supported.FiniteChainAgreement
public import OpenTuring.SetTheory.Supported.FiniteChainSupportBounds
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Omega.NaturalBounds

/-! Common-support bounds for fixed finite prefixes of a represented
type chain. The containing chain may have nonstandard internal length;
the proof uses only the indicated finite prefix and its actual actions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.OmegaInterpretation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chain_prefix_common_support_bound {n : Nat} {levels count : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin (n + 1) → V) (initial : indices (Fin.last n) = 0)
    (available : ∀ i, indices i ∈ succ count)
    (bounded : ∀ i, znth levels (indices i) ∈ succ (top : V))
    (proper : ∀ i, znth levels (indices i) ≠ 0)
    (adjacent : ∀ i : Fin n, indices i.castSucc = succ (indices i.succ))
    (sort : Fin (n + 1)) {source support : V}
    (typed : source ⊆ value (types ladder top) (znth levels (indices sort)))
    (finite : InternallyFinite support)
    (supportType : support ⊆ tokens (pool ladder top) (znth levels 0))
    (supported : ∀ object ∈ source,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (indices sort) graph object = object) support) :
    source ≤# ladder.level (succ (znth levels 0)) := by
  have natural : ∀ i, indices i ∈ (ω : V) := fun i =>
    IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ (available i)
  have increases : ∀ i : Fin n,
      znth levels (indices i.castSucc) ∈ znth levels (indices i.succ) := by
    intro i
    rw [adjacent i]
    exact chain.descends _ (chain.index_previous (adjacent i ▸ available i.castSucc))
  have fixed : ∀ object ∈ source,
      Supports (automorphisms (pool ladder top) (books ladder top)
        (znth levels (indices (Fin.last n))))
        (fun graph => preobjectAct (maps ladder top (znth levels (indices sort)))
          (chainTokenMaps (pool ladder top) (fun i => znth levels (indices i)) graph sort) object = object)
        support := by
    intro object member graph graphIn pointsFixed
    rw [chainTokenMaps_derivativeChain (pool ladder top) levels graph indices initial natural adjacent sort]
    exact supported object member graph (by simpa only [initial] using graphIn) pointsFixed
  simpa only [initial] using finite_chain_common_support_bound ladder top
    (fun i => znth levels (indices i)) bounded proper increases sort typed finite
    (by simpa only [initial] using supportType) fixed

theorem chain_initial_common_support_bound {n : Nat} {levels count : V}
    (chain : LevelChain (pool ladder top) levels count)
    (within : succ (n : V) ⊆ succ count)
    (bounded : ∀ i ∈ succ (n : V), znth levels i ∈ succ (top : V))
    (proper : ∀ i ∈ succ (n : V), znth levels i ≠ 0)
    {source support : V}
    (typed : source ⊆ value (types ladder top) (znth levels (n : V)))
    (finite : InternallyFinite support)
    (supportType : support ⊆ tokens (pool ladder top) (znth levels 0))
    (supported : ∀ object ∈ source,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (n : V) graph object = object) support) :
    source ≤# ladder.level (succ (znth levels 0)) := by
  have position : ∀ i : Fin (n + 1), prefixIndices (V := V) n i ∈ succ (n : V) := by
    intro i
    simpa only [prefixIndices, num_succ_def] using ofNat_mem_of_lt (V := V) i.rev.isLt
  exact chain_prefix_common_support_bound ladder top chain (prefixIndices n) (prefixIndices_last n)
    (fun i => within _ (position i)) (fun i => bounded _ (position i))
    (fun i => proper _ (position i)) (fun i => prefixIndices_adjacent i) 0
    (by simpa only [prefixIndices_zero] using typed) finite supportType
    (by simpa only [prefixIndices_zero] using supported)

end OpenTuring.SetTheory.Supported.Tower
