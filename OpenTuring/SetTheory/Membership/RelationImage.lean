module
public import OpenTuring.SetTheory.Membership.Context

/-! Images of internal sets under an arbitrary binary relation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E R : V → V → Prop}

def RelationImage (E R : V → V → Prop) (source image : V) : Prop :=
  ∀ y, E y image ↔ ∃ x, E x source ∧ R x y

theorem RelationImage.unique (extensional : Extensional E) {source a b : V}
    (first : RelationImage E R source a) (second : RelationImage E R source b) : a = b :=
  extensional a b (fun x => (first x).trans (second x).symm)

theorem RelationImage.misses {source image point : V} (spec : RelationImage E R source image)
    (omitted : ∀ x, ¬R x point) : ¬E point image := by
  intro member
  obtain ⟨x, _, relation⟩ := (spec point).mp member
  exact omitted x relation

theorem RelationImage.injective (extensional : Extensional E)
    (total : ∀ x, ∃ y, R x y) (unique : ∀ x z y, R x y → R z y → x = z)
    {a b image : V} (first : RelationImage E R a image) (second : RelationImage E R b image) :
    a = b := by
  have included {a b image : V} (first : RelationImage E R a image)
      (second : RelationImage E R b image) : Subset E a b := by
    intro x hx
    obtain ⟨y, relation⟩ := total x
    obtain ⟨z, hz, other⟩ := (second y).mp ((first y).mpr ⟨x, hx, relation⟩)
    exact (unique x z y relation other).symm ▸ hz
  exact Subset.antisymm extensional (included first second) (included second first)

end OpenTuring.SetTheory.Membership
