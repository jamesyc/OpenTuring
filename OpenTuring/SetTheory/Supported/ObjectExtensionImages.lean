module
public import OpenTuring.SetTheory.Supported.ObjectExtensions
public import OpenTuring.SetTheory.Supported.InverseImages

/-! Every extension of a preobject commutes with its actual image, including
the raw and empty cases. The alternate case uses the earlier decoder/action
compatibility already proved by the labelled-path construction. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem objectExtension_move {pool types books decoders height maps object level : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (compatible : AlternatesCompatible pool types books decoders height maps)
    (formed : Preobject pool types height object) (below : level ∈ height) :
    objectExtension pool books decoders (movePreobject maps object) level =
      image (value maps level) (objectExtension pool books decoders object level) := by
  by_cases empty : kpair.π₂ object = ∅
  · rw [formed.contents_empty_iff.mp empty]
    simp only [movePreobject_empty,objectExtension_empty,relationImage_empty]
  · have typed := formed.2.2 empty
    have movedLevel := movePreobject_level permutations formed empty
    by_cases distinguished : level = kpair.π₁ object
    · have movedDistinguished : level = kpair.π₁ (movePreobject maps object) :=
        distinguished.trans movedLevel.symm
      have reads : objectExtension pool books decoders (movePreobject maps object) level =
          kpair.π₂ (movePreobject maps object) := by
        rw [movedDistinguished,objectExtension_distinguished]
      rw [reads,distinguished,objectExtension_distinguished,movePreobject_contents]
    · have movedDifferent : level ≠ kpair.π₁ (movePreobject maps object) := by
        rw [movedLevel]
        exact distinguished
      by_cases raw : level = 0
      · simp only [objectExtension,ite_eq_right distinguished,ite_eq_right movedDifferent,
          ite_eq_left raw,relationImage_empty]
      · rw [objectExtension_alternate movedDifferent raw,objectExtension_alternate distinguished raw,
          movedLevel,movePreobject_contents]
        exact (compatible _ typed.1 _ below raw (fun same => distinguished same.symm) _ typed.2).symm

theorem objectExtension_fixed_image {pool types books decoders height maps object level : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (compatible : AlternatesCompatible pool types books decoders height maps)
    (formed : Preobject pool types height object) (below : level ∈ height)
    (fixed : movePreobject maps object = object) :
    image (value maps level) (objectExtension pool books decoders object level) =
      objectExtension pool books decoders object level := by
  have same := objectExtension_move permutations compatible formed below
  rw [fixed] at same
  exact same.symm

theorem objectExtension_membership_image {pool types books decoders height maps object level source target : V}
    (permutations : ∀ beta ∈ height, Permutation (typeAt pool types beta) (value maps beta))
    (compatible : AlternatesCompatible pool types books decoders height maps)
    (formed : Preobject pool types height object) (below : level ∈ height)
    (edge : (⟨source,target⟩ₖ : V) ∈ value maps level) :
    target ∈ objectExtension pool books decoders (movePreobject maps object) level ↔
      source ∈ objectExtension pool books decoders object level := by
  rw [objectExtension_move permutations compatible formed below,mem_relationImage]
  constructor
  · rintro ⟨previous,member,previousEdge⟩
    exact (permutations level below).injective previous source target previousEdge edge ▸ member
  · exact fun member => ⟨source,member,edge⟩

end OpenTuring.SetTheory.Supported
