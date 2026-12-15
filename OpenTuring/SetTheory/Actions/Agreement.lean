module
public import OpenTuring.SetTheory.Actions.GroupActions

/-! Two represented permutations agreeing on a support have the same
action on the supported object. Only the actual group and action laws are
used; the object domain need not be represented by a set. -/
@[expose] public section
namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem GroupAction.eq_of_agree_on_support {carrier family points first second object : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain object) (support : Supports family (fun graph => act graph object = object) points)
    (included : points ⊆ carrier) (one : first ∈ family) (two : second ∈ family)
    (agree : ∀ point ∈ points, ∀ target, (⟨point,target⟩ₖ : V) ∈ first →
      (⟨point,target⟩ₖ : V) ∈ second) : act first object = act second object := by
  have inverseIn := group.reverse_mem second two
  have differenceIn := group.compose_mem first one (reverseGraph second) inverseIn
  have differenceFixes : Fixes (SetTheory.compose first (reverseGraph second)) points := by
    intro point member
    obtain ⟨target,_,edge⟩ := exists_of_mem_function (group.permutation first one).function
      point (included point member)
    exact kpair_mem_compose_iff.mpr ⟨target,edge,reverseGraph_entry.mpr (agree point member target edge)⟩
  have fixed := support _ differenceIn differenceFixes
  change act (SetTheory.compose first (reverseGraph second)) object = object at fixed
  rw [action.compose first one (reverseGraph second) inverseIn object typed] at fixed
  have forward := congrArg (act second) fixed
  rwa [action.apply_reverse group two (action.preserves first one object typed)] at forward

end OpenTuring.SetTheory.Actions
