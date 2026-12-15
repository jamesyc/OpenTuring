module
public import OpenTuring.SetTheory.Supported.TypedRelationsComprehension
public import OpenTuring.SetTheory.Supported.TypedSelectionGuards

/-! Total defaults in actual tower types and a definable guard which
preserves an already typed candidate. This is useful when a local operation
is called outside the proper finite slice on which its readback law applies. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def typeDefault (level : V) : V := order.leastMember (value (types ladder top) level)

theorem typeDefault_defined : ℒₛₑₜ-function₁[V] (typeDefault ladder top) := by
  unfold typeDefault
  exact Language.DefinableFunction₁.comp (hF := order.leastMember_defined) (by definability)

theorem typeDefault_mem {level : V} (inside : level ∈ succ (top : V)) (proper : level ≠ 0) :
    typeDefault ladder top level ∈ value (types ladder top) level :=
  order.leastMember_mem ⟨emptyPreobject,empty_mem ladder top inside proper⟩

noncomputable def typeGuard (level object : V) : V :=
  boundedFallback order (value (types ladder top) level) object

theorem typeGuard_defined : ℒₛₑₜ-function₂[V] (typeGuard ladder top) := by
  unfold typeGuard
  exact Language.DefinableFunction₂.comp (hF := boundedFallback_defined order)
    (by definability) (Language.DefinableFunction.projection 1)

theorem typeGuard_of_mem {level object : V} (inside : object ∈ value (types ladder top) level) :
    typeGuard ladder top level object = object := boundedFallback_of_mem order inside

theorem typeGuard_mem {level : V} (inside : level ∈ succ (top : V)) (proper : level ≠ 0) (object : V) :
    typeGuard ladder top level object ∈ value (types ladder top) level :=
  boundedFallback_mem order ⟨emptyPreobject,empty_mem ladder top inside proper⟩ object

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
