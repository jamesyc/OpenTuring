module
public import OpenTuring.SetTheory.Membership.Bijection

/-! Small finite membership cardinalities, without external cardinal-number
assumptions. These predicates apply to the members of an internal object. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop}

def Two (E : V → V → Prop) (a : V) : Prop :=
  ∃ x y, x ≠ y ∧ Pair E x y a

def AtLeastTwo (E : V → V → Prop) (a : V) : Prop :=
  ∃ x y, E x a ∧ E y a ∧ x ≠ y

def AtLeastThree (E : V → V → Prop) (a : V) : Prop :=
  ∃ x y z, E x a ∧ E y a ∧ E z a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem Two.atLeastTwo {a : V} (h : Two E a) : AtLeastTwo E a := by
  obtain ⟨x, y, different, spec⟩ := h
  exact ⟨x, y, (spec x).mpr (.inl rfl), (spec y).mpr (.inr rfl), different⟩

theorem Two.not_atLeastThree {a : V} (h : Two E a) : ¬AtLeastThree E a := by
  obtain ⟨x, y, _, spec⟩ := h
  rintro ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩
  rcases (spec u).mp hu with rfl | rfl <;>
    rcases (spec v).mp hv with rfl | rfl <;>
    rcases (spec w).mp hw with rfl | rfl <;> contradiction

theorem AtLeastTwo.mono {a b : V} (h : AtLeastTwo E a) (injection : Injects E a b) : AtLeastTwo E b := by
  obtain ⟨x, y, hx, hy, different⟩ := h
  obtain ⟨graph, valid⟩ := injection
  obtain ⟨u, xu, _⟩ := valid.functionOn.1 x hx
  obtain ⟨v, yv, _⟩ := valid.functionOn.1 y hy
  refine ⟨u, v, valid.into x u xu, valid.into y v yv, ?_⟩
  intro same
  subst v
  exact different (valid.unique x y u xu yv)

theorem AtLeastThree.mono {a b : V} (h : AtLeastThree E a) (injection : Injects E a b) : AtLeastThree E b := by
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := h
  obtain ⟨graph, valid⟩ := injection
  obtain ⟨u, xu, _⟩ := valid.functionOn.1 x hx
  obtain ⟨v, yv, _⟩ := valid.functionOn.1 y hy
  obtain ⟨w, zw, _⟩ := valid.functionOn.1 z hz
  refine ⟨u, v, w, valid.into x u xu, valid.into y v yv, valid.into z w zw, ?_, ?_, ?_⟩
  · intro same; subst v; exact xy (valid.unique x y u xu yv)
  · intro same; subst w; exact xz (valid.unique x z u xu zw)
  · intro same; subst w; exact yz (valid.unique y z v yv zw)

end OpenTuring.SetTheory.Membership
