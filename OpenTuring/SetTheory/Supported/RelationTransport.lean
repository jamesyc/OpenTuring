module
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Supported.TypedStageActions
public import OpenTuring.SetTheory.Supported.TypedSyntax
public import OpenTuring.SetTheory.Supported.RelationSupports

/-! Typed relation transport along an actual internally finite chain.
A fixed finite relation formula may use any consecutive finite part of
the chain. Its invariance is derived from the constructed tower actions;
only the supports of its actual parameters are supplied by the caller. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem chain_group_action_at {levels count index : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : index ∈ succ count)
    (bounded : znth levels index ∈ succ (top : V)) (proper : znth levels index ≠ 0) :
    GroupAction (tokens (pool ladder top) (znth levels 0))
      (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun object => object ∈ value (types ladder top) (znth levels index))
      (chainAction ladder top levels index) := by
  apply (group_action ladder top bounded proper).pullback
    (fun graph => derivativeChain (pool ladder top) levels graph index)
  · intro graph graphIn
    exact (mem_automorphisms ..).mpr
      (chain.derivative_automorphism (ladder.closed top) ((mem_automorphisms ..).mp graphIn) index inside)
  · exact chain.derivative_identity (ladder.closed top) index inside
  · intro first firstIn second secondIn
    exact chain.derivative_compose (ladder.closed top)
      ((mem_automorphisms ..).mp firstIn) ((mem_automorphisms ..).mp secondIn) index inside

theorem chain_action_entry_at {levels count index graph object : V}
    (chain : LevelChain (pool ladder top) levels count) (inside : index ∈ succ count)
    (bounded : znth levels index ∈ succ (top : V)) (proper : znth levels index ≠ 0)
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (objectIn : object ∈ value (types ladder top) (znth levels index)) :
    (⟨object, chainAction ladder top levels index graph object⟩ₖ : V) ∈
      value (value (actions ladder top) (znth levels index))
        (derivativeChain (pool ladder top) levels graph index) :=
  (ordinary ladder top bounded proper).action_entries _
    ((mem_automorphisms ..).mpr
      (chain.derivative_automorphism (ladder.closed top) ((mem_automorphisms ..).mp graphIn) index inside))
    object objectIn

theorem chain_formula_action {height n : Nat} {sorts : Fin n → Fin height}
    {levels count graph : V} (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin height → V) (available : ∀ sort, indices sort ∈ succ count)
    (bounded : ∀ sort, znth levels (indices sort) ∈ succ (top : V))
    (proper : ∀ sort, znth levels (indices sort) ≠ 0)
    (adjacent : ∀ lower upper, NextSort lower upper → indices lower = succ (indices upper))
    (graphIn : graph ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (formula : TypedFormula sorts) (env : Fin n → V)
    (typed : ∀ i, env i ∈ value (types ladder top) (znth levels (indices (sorts i)))) :
    formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        (fun sort => znth levels (indices sort)) env ↔
      formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        (fun sort => znth levels (indices sort))
        (fun i => chainAction ladder top levels (indices (sorts i)) graph (env i)) := by
  let tokenMaps := fun sort => derivativeChain (pool ladder top) levels graph (indices sort)
  have tokenAutomorphisms : ∀ sort, tokenMaps sort ∈
      automorphisms (pool ladder top) (books ladder top) (znth levels (indices sort)) :=
    fun sort => (mem_automorphisms ..).mpr
      (chain.derivative_automorphism (ladder.closed top) ((mem_automorphisms ..).mp graphIn)
        (indices sort) (available sort))
  have steps {lower upper} (next : NextSort lower upper) : indices upper ∈ count := by
    apply chain.index_previous
    rw [← adjacent lower upper next]
    exact available lower
  have increases : ∀ lower upper, NextSort lower upper →
      znth levels (indices lower) ∈ znth levels (indices upper) := by
    intro lower upper next
    rw [adjacent lower upper next]
    exact chain.descends _ (steps next)
  have derivatives : ∀ lower upper, NextSort lower upper →
      tokenMaps lower = derivative (pool ladder top)
        (znth levels (indices lower)) (znth levels (indices upper)) (tokenMaps upper) := by
    intro lower upper next
    have natural : indices upper ∈ (ω : V) :=
      IsTransitive.ω.transitive _ (ω_succ_closed chain.natural) _ (available upper)
    simp only [tokenMaps, adjacent lower upper next, derivativeChain_succ _ _ _ natural]
  apply formula.holds_image
    (typed_permutations_of_stages proper
      (fun sort => ordinary ladder top (bounded sort) (proper sort)) tokenAutomorphisms)
    (preservesTypedMembership_of_stages (ladder.closed top)
      (fun sort => ⟨(chain.indices _ (available sort)).2,
        (chain.indices _ (available sort)).1, proper sort⟩)
      increases (raw_decoder ladder top)
      (fun sort => lower_decoding ladder top (bounded sort))
      (fun sort => lower_ordinary ladder top (bounded sort))
      (fun sort => ordinary ladder top (bounded sort) (proper sort)) tokenAutomorphisms derivatives)
  exact fun i => chain_action_entry_at ladder top chain (available (sorts i))
    (bounded (sorts i)) (proper (sorts i)) graphIn (typed i)

theorem typed_relation_support {height n : Nat} {parameterSorts : Fin n → Fin height}
    {sourceSort targetSort : Fin height} {levels count frame support source target : V}
    (chain : LevelChain (pool ladder top) levels count)
    (indices : Fin height → V) (available : ∀ sort, indices sort ∈ succ count)
    (bounded : ∀ sort, znth levels (indices sort) ∈ succ (top : V))
    (proper : ∀ sort, znth levels (indices sort) ≠ 0)
    (adjacent : ∀ lower upper, NextSort lower upper → indices lower = succ (indices upper))
    (formula : TypedFormula (Fin.cases sourceSort (Fin.cases targetSort parameterSorts)))
    (parameters : Fin n → V)
    (parameterType : ∀ i,
      parameters i ∈ value (types ladder top) (znth levels (indices (parameterSorts i))))
    (parameterSupport : ∀ i,
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels (indices (parameterSorts i)) graph (parameters i) =
          parameters i) frame)
    (sourceIn : source ∈ value (types ladder top) (znth levels (indices sourceSort)))
    (targetIn : target ∈ value (types ladder top) (znth levels (indices targetSort)))
    (edge : formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
      (fun sort => znth levels (indices sort)) (source :> target :> parameters))
    (unique : ∀ first second partner,
      first ∈ value (types ladder top) (znth levels (indices sourceSort)) →
      second ∈ value (types ladder top) (znth levels (indices sourceSort)) →
      partner ∈ value (types ladder top) (znth levels (indices targetSort)) →
      formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        (fun sort => znth levels (indices sort)) (first :> partner :> parameters) →
      formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
        (fun sort => znth levels (indices sort)) (second :> partner :> parameters) → first = second)
    (partner : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun graph => chainAction ladder top levels (indices targetSort) graph target = target) support) :
    Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun graph => chainAction ladder top levels (indices sourceSort) graph source = source) (frame ∪ support) := by
  let allSorts : Fin (n + 2) → Fin height := Fin.cases sourceSort (Fin.cases targetSort parameterSorts)
  let relation (first second : V) : Prop :=
    first ∈ value (types ladder top) (znth levels (indices sourceSort)) ∧
    second ∈ value (types ladder top) (znth levels (indices targetSort)) ∧
    formula.Holds (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top)
      (fun sort => znth levels (indices sort)) (first :> second :> parameters)
  apply supports_unique_preimage_union (relation := relation) partner ⟨sourceIn, targetIn, edge⟩
    (fun first second value one two => unique first second value one.1 two.1 one.2.1 one.2.2 two.2.2)
  intro graph graphIn fixed first second related
  have sourceAction := chain_group_action_at ladder top chain (available sourceSort) (bounded sourceSort) (proper sourceSort)
  have targetAction := chain_group_action_at ladder top chain (available targetSort) (bounded targetSort) (proper targetSort)
  refine ⟨sourceAction.preserves graph graphIn first related.1,
    targetAction.preserves graph graphIn second related.2.1, ?_⟩
  have inputs : ∀ i : Fin (n + 2),
      (first :> second :> parameters) i ∈ value (types ladder top)
        (znth levels (indices (allSorts i))) := by
    intro i
    cases i using Fin.cases with
    | zero => exact related.1
    | succ i =>
      cases i using Fin.cases with
      | zero => exact related.2.1
      | succ i => exact parameterType i
  have moved := (chain_formula_action ladder top chain indices available bounded proper adjacent graphIn
    formula (first :> second :> parameters) inputs).mp related.2.2
  have same : (fun i : Fin (n + 2) => chainAction ladder top levels
      (indices (allSorts i)) graph
      ((first :> second :> parameters) i)) =
      chainAction ladder top levels (indices sourceSort) graph first :>
        chainAction ladder top levels (indices targetSort) graph second :> parameters := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact parameterSupport i graph graphIn fixed
  rw [same] at moved
  exact moved

end OpenTuring.SetTheory.Supported.Tower
