module
public import OpenTuring.SetTheory.Actions.Support

/-! Transfer of a support backwards through a relation with unique
preimages. The relation is preserved only by the indicated stabilizer;
there is no assumption that a least-witness operation is equivariant. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem supports_unique_preimage {family support source target : V}
    {sourceAct targetAct : V → V → V} {relation : V → V → Prop}
    (partner : Supports family (fun graph => targetAct graph target = target) support)
    (edge : relation source target)
    (unique : ∀ first second value, relation first value → relation second value → first = second)
    (preserved : ∀ graph ∈ family, Fixes graph support → ∀ first second,
      relation first second → relation (sourceAct graph first) (targetAct graph second)) :
    Supports family (fun graph => sourceAct graph source = source) support := by
  intro graph graphIn fixed
  have moved := preserved graph graphIn fixed source target edge
  rw [partner graph graphIn fixed] at moved
  exact unique _ _ target moved edge

theorem supports_unique_preimage_union {family frame support source target : V}
    {sourceAct targetAct : V → V → V} {relation : V → V → Prop}
    (partner : Supports family (fun graph => targetAct graph target = target) support)
    (edge : relation source target)
    (unique : ∀ first second value, relation first value → relation second value → first = second)
    (preserved : ∀ graph ∈ family, Fixes graph frame → ∀ first second,
      relation first second → relation (sourceAct graph first) (targetAct graph second)) :
    Supports family (fun graph => sourceAct graph source = source) (frame ∪ support) :=
  supports_unique_preimage
    (partner.mono (fun _ inside => mem_union_iff.mpr (.inr inside))) edge unique
    (fun graph graphIn fixed => preserved graph graphIn
      (fixed.mono (fun _ inside => mem_union_iff.mpr (.inl inside))))

end OpenTuring.SetTheory.Supported
