module
public import OpenTuring.SetTheory.Supported.TowerChainSupports
public import OpenTuring.SetTheory.Actions.FiniteSupports

/-! Common frames for internally finite families of objects whose supports
are raised along different represented chains. Every chain starts at the
same stage; its endpoint and its internally finite length may vary with the
parameter. The frame is an actual closed, internally finite set in the
pool, constructed from the proved individual supports. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem mixed_chain_fixed_defined (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects) :
    ℒₛₑₜ-relation[V] (fun parameter graph =>
      chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
        objects parameter) :=
  Language.DefinableRel.comp (P := Eq)
    (Language.DefinableFunction₄.comp (F := chainAction ladder top)
      (hF := chainAction_uniform_defined ladder top)
      (Language.DefinableFunction₁.comp (F := levels) (hF := levelsDefined)
        (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := counts) (hF := countsDefined)
        (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (F := objects) (hF := objectsDefined)
        (Language.DefinableFunction.projection 0)))
    (Language.DefinableFunction₁.comp (F := objects) (hF := objectsDefined)
      (Language.DefinableFunction.projection 0))

theorem mixed_chain_support_exists {parameters height : V}
    (finite : InternallyFinite parameters)
    (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (chains : ∀ parameter ∈ parameters,
      LevelChain (pool ladder top) (levels parameter) (counts parameter))
    (initial : ∀ parameter ∈ parameters, znth (levels parameter) 0 = height)
    (bounded : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ∈ succ (top : V))
    (proper : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ≠ 0)
    (typed : ∀ parameter ∈ parameters,
      objects parameter ∈ value (types ladder top) (znth (levels parameter) (counts parameter))) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens (pool ladder top) height ∧
      ∀ parameter ∈ parameters,
        Supports (automorphisms (pool ladder top) (books ladder top) height)
          (fun graph => chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
            objects parameter) support := by
  apply finite_support_union finite
  · exact mixed_chain_fixed_defined ladder top levels counts objects levelsDefined countsDefined objectsDefined
  · intro parameter member
    simpa only [initial parameter member] using
      chain_support_exists ladder top (chains parameter member) (bounded parameter member)
        (proper parameter member) (typed parameter member)

theorem mixed_chain_closed_support_exists {parameters height : V}
    (heightIn : height ∈ succ (top : V)) (finite : InternallyFinite parameters)
    (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (chains : ∀ parameter ∈ parameters,
      LevelChain (pool ladder top) (levels parameter) (counts parameter))
    (initial : ∀ parameter ∈ parameters, znth (levels parameter) 0 = height)
    (bounded : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ∈ succ (top : V))
    (proper : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ≠ 0)
    (typed : ∀ parameter ∈ parameters,
      objects parameter ∈ value (types ladder top) (znth (levels parameter) (counts parameter))) :
    ∃ support ∈ pool ladder top,
      ClosedTokens (pool ladder top) (books ladder top) height support ∧ InternallyFinite support ∧
      ∀ parameter ∈ parameters,
        Supports (automorphisms (pool ladder top) (books ladder top) height)
          (fun graph => chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
            objects parameter) support := by
  obtain ⟨seed, seedFinite, seedTyped, supported⟩ := mixed_chain_support_exists ladder top finite
    levels counts objects levelsDefined countsDefined objectsDefined chains initial bounded proper typed
  obtain ⟨support, supportFinite, generated, supportIn⟩ := tokenClosure_exists (ladder.closed top)
    (index_in_pool ladder top heightIn) (books ladder top) seedFinite seedTyped
  exact ⟨support, supportIn, generated.1, supportFinite,
    fun parameter member => (supported parameter member).mono generated.2.1⟩

/-- A common frame can be chosen least by inclusion among all closed
internally finite common supports. The subgroup laws are proved for the
actual mixed actions before applying the generic intersection theorem. -/
theorem mixed_chain_least_support_exists {parameters height : V}
    (heightIn : height ∈ succ (top : V)) (finite : InternallyFinite parameters)
    (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects)
    (chains : ∀ parameter ∈ parameters,
      LevelChain (pool ladder top) (levels parameter) (counts parameter))
    (initial : ∀ parameter ∈ parameters, znth (levels parameter) 0 = height)
    (bounded : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ∈ succ (top : V))
    (proper : ∀ parameter ∈ parameters, znth (levels parameter) (counts parameter) ≠ 0)
    (typed : ∀ parameter ∈ parameters,
      objects parameter ∈ value (types ladder top) (znth (levels parameter) (counts parameter))) :
    ∃ least ∈ pool ladder top,
      ClosedFiniteSupport (pool ladder top) (books ladder top) height
        (fun graph => ∀ parameter ∈ parameters,
          chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
            objects parameter) least ∧
      ∀ other,
        ClosedFiniteSupport (pool ladder top) (books ladder top) height
          (fun graph => ∀ parameter ∈ parameters,
            chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
              objects parameter) other → least ⊆ other := by
  let H := fun graph => ∀ parameter ∈ parameters,
    chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) = objects parameter
  have defined : ℒₛₑₜ-predicate[V] H := by
    have memberDefined : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V => v 0 ∈ parameters) := by
      definability
    exact Language.Definable.all (memberDefined.imp
      (mixed_chain_fixed_defined ladder top levels counts objects levelsDefined countsDefined objectsDefined))
  have stabilizers : ∀ parameter ∈ parameters,
      SubgroupPredicate (automorphisms (pool ladder top) (books ladder top) height)
        (fun graph => chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
          objects parameter) := by
    intro parameter member
    have action := chain_group_action ladder top (chains parameter member)
      (bounded parameter member) (proper parameter member)
    rw [initial parameter member] at action
    exact action.stabilizer
      (automorphism_family (ladder.closed top) (index_in_pool ladder top heightIn) (books ladder top))
      (typed parameter member)
  have subgroup : SubgroupPredicate (automorphisms (pool ladder top) (books ladder top) height) H := {
    compose := fun first firstIn firstFixed second secondIn secondFixed parameter member =>
      (stabilizers parameter member).compose first firstIn (firstFixed parameter member)
        second secondIn (secondFixed parameter member)
    reverse := fun graph graphIn fixed parameter member =>
      (stabilizers parameter member).reverse graph graphIn (fixed parameter member) }
  obtain ⟨seed, seedFinite, seedTyped, supported⟩ := mixed_chain_support_exists ladder top finite
    levels counts objects levelsDefined countsDefined objectsDefined chains initial bounded proper typed
  obtain ⟨least, good, minimal⟩ := least_support_exists (ladder.closed top)
    (index_in_pool ladder top heightIn) defined subgroup seedFinite seedTyped
    (fun graph graphIn fixed parameter member => supported parameter member graph graphIn fixed)
  exact ⟨least, (ladder.closed top).finite good.2.1
    (fun token member => (good.1.1 token member).in_closedPool (ladder.closed top)), good, minimal⟩

end OpenTuring.SetTheory.Supported.Tower
