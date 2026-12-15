module
public import OpenTuring.SetTheory.Supported.TowerMixedSupports
public import OpenTuring.SetTheory.Supported.FiniteSupportSelection

/-! The least mixed frame is a definable operation on the actual family
of parameters. Valid internally finite families satisfy its specification
by the tower construction. Height and parameter-family arguments vary
uniformly in the same first-order definition. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def mixedFrame (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects) (height parameters : V) : V :=
  selectFamilySupport order (pool ladder top) (books ladder top)
    (fun parameter graph => chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
      objects parameter)
    (mixed_chain_fixed_defined ladder top levels counts objects levelsDefined countsDefined objectsDefined)
    height parameters

theorem mixedFrame_defined (levels counts objects : V → V)
    (levelsDefined : ℒₛₑₜ-function₁[V] levels)
    (countsDefined : ℒₛₑₜ-function₁[V] counts)
    (objectsDefined : ℒₛₑₜ-function₁[V] objects) :
    ℒₛₑₜ-function₂[V] (mixedFrame ladder top levels counts objects levelsDefined countsDefined objectsDefined) :=
  selectFamilySupport_defined order (pool ladder top) (books ladder top)
    (mixed_chain_fixed_defined ladder top levels counts objects levelsDefined countsDefined objectsDefined)

theorem mixedFrame_spec {parameters height : V}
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
    mixedFrame ladder top levels counts objects levelsDefined countsDefined objectsDefined height parameters ∈
      pool ladder top ∧
    LeastFamilySupport (pool ladder top) (books ladder top) height
      (fun parameter graph => chainAction ladder top (levels parameter) (counts parameter) graph (objects parameter) =
        objects parameter) parameters
      (mixedFrame ladder top levels counts objects levelsDefined countsDefined objectsDefined height parameters) := by
  obtain ⟨least, _, good, minimal⟩ := mixed_chain_least_support_exists ladder top heightIn finite
    levels counts objects levelsDefined countsDefined objectsDefined chains initial bounded proper typed
  have selected := selectFamilySupport_spec order (pool ladder top) (books ladder top)
    (mixed_chain_fixed_defined ladder top levels counts objects levelsDefined countsDefined objectsDefined)
    ⟨least, good, minimal⟩
  exact ⟨(ladder.closed top).finite selected.1.2.1
    (fun token member => (selected.1.1.1 token member).in_closedPool (ladder.closed top)), selected⟩

end OpenTuring.SetTheory.Supported.Tower
