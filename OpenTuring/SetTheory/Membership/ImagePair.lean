module
public import OpenTuring.SetTheory.Membership.RelationImage
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! An ordered-pair construction from a total injective image operation that
omits a marker. The proof uses full extensionality and explicit image sets. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E R : V → V → Prop}

def ImagePair (E R : V → V → Prop) (marker left right pair : V) : Prop :=
  ∀ member, E member pair ↔
    (∃ a, E a left ∧ RelationImage E R a member) ∨
    (∃ b image, E b right ∧ RelationImage E R b image ∧ Adjoin E image marker member)

theorem ImagePair.unique (extensional : Extensional E) {marker a b p q : V}
    (first : ImagePair E R marker a b p) (second : ImagePair E R marker a b q) : p = q :=
  extensional p q (fun x => (first x).trans (second x).symm)

theorem ImagePair.injective (extensional : Extensional E)
    (images : ∀ a, ∃ image, RelationImage E R a image)
    (adjoins : ∀ a x, ∃ b, Adjoin E a x b)
    (total : ∀ x, ∃ y, R x y) (unique : ∀ x z y, R x y → R z y → x = z)
    {marker a b c d p : V} (omitted : ∀ x, ¬R x marker)
    (first : ImagePair E R marker a b p) (second : ImagePair E R marker c d p) :
    a = c ∧ b = d := by
  have leftIncluded {a b c d p : V} (first : ImagePair E R marker a b p)
      (second : ImagePair E R marker c d p) : Subset E a c := by
    intro x hx
    obtain ⟨image, imageSpec⟩ := images x
    have member : E image p := (first image).mpr (.inl ⟨x, hx, imageSpec⟩)
    rcases (second image).mp member with ⟨y, hy, other⟩ | ⟨y, tagged, _, _, tag⟩
    · exact (imageSpec.injective extensional total unique other).symm ▸ hy
    · exact (imageSpec.misses omitted ((tag marker).mpr (.inr rfl))).elim
  have rightIncluded {a b c d p : V} (first : ImagePair E R marker a b p)
      (second : ImagePair E R marker c d p) : Subset E b d := by
    intro x hx
    obtain ⟨image, imageSpec⟩ := images x
    obtain ⟨tagged, tagSpec⟩ := adjoins image marker
    have member : E tagged p := (first tagged).mpr (.inr ⟨x, image, hx, imageSpec, tagSpec⟩)
    rcases (second tagged).mp member with ⟨y, _, other⟩ | ⟨y, otherImage, hy, otherSpec, otherTag⟩
    · exact (other.misses omitted ((tagSpec marker).mpr (.inr rfl))).elim
    · have sameImage : image = otherImage := tagSpec.injective_of_fresh extensional otherTag
        (imageSpec.misses omitted) (otherSpec.misses omitted)
      subst otherImage
      exact (imageSpec.injective extensional total unique otherSpec).symm ▸ hy
  exact ⟨Subset.antisymm extensional (leftIncluded first second) (leftIncluded second first),
    Subset.antisymm extensional (rightIncluded first second) (rightIncluded second first)⟩

end OpenTuring.SetTheory.Membership
