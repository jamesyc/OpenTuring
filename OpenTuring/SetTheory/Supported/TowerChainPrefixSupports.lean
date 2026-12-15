module
public import OpenTuring.SetTheory.Supported.DerivativeChainPrefixes
public import OpenTuring.SetTheory.Supported.TowerMixedSupports
public import OpenTuring.SetTheory.Supported.RelationTransport

/-! Individual and common supports at arbitrary positions of one
represented chain. Prefix restriction is a proved construction, so a
caller need not supply a separate correctly truncated chain for each
object in an internally finite family. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chainAction_prefix {levels count index : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : index ∈ succ count)
    (graph object : V) :
    chainAction ladder top (levels ↾ (succ index)) index graph object =
      chainAction ladder top levels index graph object := by
  unfold chainAction
  rw [chain.prefix_value inside (mem_succ_self index), chain.derivative_prefix inside]

theorem chain_support_exists_at {levels count index object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : index ∈ succ count)
    (bounded : znth levels index ∈ succ (top : V)) (proper : znth levels index ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels index)) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens (pool ladder top) (znth levels 0) ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels index graph object = object) support := by
  have natural := IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside
  have zeroIn : (0 : V) ∈ succ index := by
    let _ := IsOrdinal.nat (ω_succ_closed natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨index, mem_succ_self index⟩
  have initial := chain.prefix_value inside zeroIn
  have endpoint := chain.prefix_value inside (mem_succ_self index)
  obtain ⟨support, finite, typed, supported⟩ := chain_support_exists ladder top (chain.prefix inside)
    (by rwa [endpoint]) (by rwa [endpoint]) (by rwa [endpoint])
  refine ⟨support, finite, ?_, ?_⟩
  · simpa only [initial] using typed
  · simpa only [initial, chainAction_prefix ladder top chain inside] using supported

theorem chain_least_support_exists_at {levels count index object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : index ∈ succ count)
    (bounded : znth levels index ∈ succ (top : V)) (proper : znth levels index ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels index)) :
    ∃ least,
      ClosedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
        (fun graph => chainAction ladder top levels index graph object = object) least ∧
      ∀ other,
        ClosedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
          (fun graph => chainAction ladder top levels index graph object = object) other → least ⊆ other := by
  have natural := IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ inside
  have zeroIn : (0 : V) ∈ succ index := by
    let _ := IsOrdinal.nat (ω_succ_closed natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨index, mem_succ_self index⟩
  have initial := chain.prefix_value inside zeroIn
  have endpoint := chain.prefix_value inside (mem_succ_self index)
  simpa only [initial, chainAction_prefix ladder top chain inside] using
    chain_least_support_exists ladder top (chain.prefix inside)
      (by rwa [endpoint]) (by rwa [endpoint]) (by rwa [endpoint])

theorem chain_family_closed_support_exists {parameters levels count : V}
    (chain : LevelChain (pool ladder top) levels count)
    (finite : InternallyFinite parameters) (positions objects : V → V)
    (positionsDefined : ℒₛₑₜ-function₁[V] positions)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (available : ∀ parameter ∈ parameters, positions parameter ∈ succ count)
    (bounded : ∀ parameter ∈ parameters, znth levels (positions parameter) ∈ succ (top : V))
    (proper : ∀ parameter ∈ parameters, znth levels (positions parameter) ≠ 0)
    (typed : ∀ parameter ∈ parameters,
      objects parameter ∈ value (types ladder top) (znth levels (positions parameter))) :
    ∃ support ∈ pool ladder top,
      ClosedTokens (pool ladder top) (books ladder top) (znth levels 0) support ∧
      InternallyFinite support ∧ ∀ parameter ∈ parameters,
        Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
          (fun graph => chainAction ladder top levels (positions parameter) graph (objects parameter) =
            objects parameter) support := by
  have defined := mixed_chain_fixed_defined ladder top (fun _ => levels) positions objects
    (Language.DefinableFunction.const levels) positionsDefined objectsDefined
  obtain ⟨seed, seedFinite, seedTyped, supported⟩ := finite_support_union finite defined
    (fun parameter member => chain_support_exists_at ladder top chain (available parameter member)
      (bounded parameter member) (proper parameter member) (typed parameter member))
  have zeroIn : (0 : V) ∈ succ count := by
    let _ := IsOrdinal.nat (ω_succ_closed chain.natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨count, mem_succ_self count⟩
  obtain ⟨support, supportFinite, generated, supportIn⟩ := tokenClosure_exists (ladder.closed top)
    (chain.indices 0 zeroIn).2 (books ladder top) seedFinite seedTyped
  exact ⟨support, supportIn, generated.1, supportFinite,
    fun parameter member => (supported parameter member).mono generated.2.1⟩

end OpenTuring.SetTheory.Supported.Tower
