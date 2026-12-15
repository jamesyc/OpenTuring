module
public import OpenTuring.SetTheory.Supported.TowerActions
public import OpenTuring.SetTheory.Supported.DerivativeChainOperations
public import OpenTuring.SetTheory.Supported.LeastSupports
public import OpenTuring.SetTheory.Actions.Agreement

/-! Supports of actual tower objects for internally finite chains.
The chain length is a natural number of the host model. Pullback of the
stage action, transport of its support, and least closed support are all
derived from the constructed tower. No external finiteness assumption is
made about the chain or its supports. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def chainAction (levels count graph object : V) : V :=
  preobjectAct (maps ladder top (znth levels count))
    (derivativeChain (pool ladder top) levels graph count) object

theorem chainAction_uniform_defined :
    ℒₛₑₜ-function₄[V] (chainAction ladder top) := by
  exact Language.DefinableFunction₃.comp (F := preobjectAct)
    (hF := preobjectAct_defines.to_definable)
    (Language.DefinableFunction₄.comp (F := lowerFamilies)
      (hF := lowerFamilies_defines.to_definable)
      (Language.DefinableFunction.const (pool ladder top))
      (Language.DefinableFunction.const (books ladder top))
      (Language.DefinableFunction.const (actions ladder top))
      (Language.DefinableFunction₂.comp (F := znth)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)))
    (Language.DefinableFunction₄.comp (F := derivativeChain)
      (hF := derivativeChain_defines.to_definable)
      (Language.DefinableFunction.const (pool ladder top))
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 3)

theorem chainAction_defined (levels count : V) :
    ℒₛₑₜ-function₂[V] (chainAction ladder top levels count) :=
  Language.DefinableFunction₄.comp (F := chainAction ladder top)
    (hF := chainAction_uniform_defined ladder top)
    (Language.DefinableFunction.const levels) (Language.DefinableFunction.const count)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)

theorem chain_group_action {levels count : V}
    (chain : LevelChain (pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (proper : znth levels count ≠ 0) :
    GroupAction (tokens (pool ladder top) (znth levels 0))
      (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun object => object ∈ value (types ladder top) (znth levels count))
      (chainAction ladder top levels count) :=
  chain.pullback_action (ladder.closed top) (group_action ladder top bounded proper)

theorem chain_support_exists {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (proper : znth levels count ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels count)) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens (pool ladder top) (znth levels 0) ∧
      Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
        (fun graph => chainAction ladder top levels count graph object = object) support := by
  obtain ⟨support, finite, typed, supported⟩ :=
    ((ordinary ladder top bounded proper).supported object member).2
  refine ⟨liftChainSupport (pool ladder top) levels count support,
    chain.lift_finite (ladder.closed top) finite typed, chain.lift_typed (ladder.closed top), ?_⟩
  exact chain.supports_lift (ladder.closed top) typed supported

/-- Leastness is relative to all internally finite closed token supports
for this actual derivative-chain action. -/
theorem chain_least_support_exists {levels count object : V}
    (chain : LevelChain (pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (proper : znth levels count ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels count)) :
    ∃ least,
      ClosedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
        (fun graph => chainAction ladder top levels count graph object = object) least ∧
      ∀ other,
        ClosedFiniteSupport (pool ladder top) (books ladder top) (znth levels 0)
          (fun graph => chainAction ladder top levels count graph object = object) other → least ⊆ other := by
  obtain ⟨support, finite, typed, supported⟩ := chain_support_exists ladder top chain bounded proper member
  have zeroIn : (0 : V) ∈ succ count := by
    let _ := IsOrdinal.nat (ω_succ_closed chain.natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨count, mem_succ_self count⟩
  have firstIn := (chain.indices 0 zeroIn).2
  have action := chain_group_action ladder top chain bounded proper
  have defined : ℒₛₑₜ-predicate[V]
      (fun graph => chainAction ladder top levels count graph object = object) := by
    let _ := chainAction_defined ladder top levels count
    definability
  exact least_support_exists (ladder.closed top) firstIn defined
    (action.stabilizer (automorphism_family (ladder.closed top) firstIn (books ladder top)) member)
    finite typed supported

/-- Local action values depend only on the represented permutation on a
support. This holds for internally nonstandard chain lengths as well. -/
theorem chain_actions_agree {levels count object support first second : V}
    (chain : LevelChain (pool ladder top) levels count)
    (bounded : znth levels count ∈ succ (top : V)) (proper : znth levels count ≠ 0)
    (member : object ∈ value (types ladder top) (znth levels count))
    (supported : Supports (automorphisms (pool ladder top) (books ladder top) (znth levels 0))
      (fun graph => chainAction ladder top levels count graph object = object) support)
    (typed : support ⊆ tokens (pool ladder top) (znth levels 0))
    (one : first ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (two : second ∈ automorphisms (pool ladder top) (books ladder top) (znth levels 0))
    (agrees : ∀ point ∈ support, ∀ target, (⟨point, target⟩ₖ : V) ∈ first →
      (⟨point, target⟩ₖ : V) ∈ second) :
    chainAction ladder top levels count first object = chainAction ladder top levels count second object := by
  have zeroIn : (0 : V) ∈ succ count := by
    let _ := IsOrdinal.nat (ω_succ_closed chain.natural)
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨count, mem_succ_self count⟩
  exact (chain_group_action ladder top chain bounded proper).eq_of_agree_on_support
    (automorphism_family (ladder.closed top) (chain.indices 0 zeroIn).2 (books ladder top))
    member supported typed one two agrees

end OpenTuring.SetTheory.Supported.Tower
