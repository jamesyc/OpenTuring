module
public import OpenTuring.SetTheory.Supported.Tower

/-! Actual group actions on the constructed stages. The action laws use
the tower recursion and its earlier-stage invariants; no cardinal bound
or support bound is needed by this interface. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem group_action {height : V} (heightIn : height ∈ succ (top : V)) (proper : height ≠ 0) :
    GroupAction (tokens (pool ladder top) height) (automorphisms (pool ladder top) (books ladder top) height)
      (fun object => object ∈ value (types ladder top) height) (preobjectAct (maps ladder top height)) := by
  rw [(equations ladder top heightIn proper).types]
  have poolIn := ladder.level_in_next (le_refl top)
  exact stage_groupAction (ladder.closed top) (index_in_pool ladder top heightIn)
    (ladder.closed top.succ) poolIn
    ((ladder.closed top.succ).transitive.transitive _ poolIn _ (index_in_pool ladder top heightIn))
    (lower_bounds ladder top heightIn) (lower_actions ladder top heightIn) (alternates ladder top heightIn)

end OpenTuring.SetTheory.Supported.Tower
