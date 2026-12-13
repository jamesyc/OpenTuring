module

/-! Total relations that preserve every simultaneous choice of images. -/

@[expose] public section
namespace OpenTuring.Graph

universe u
variable {α : Type u}

/-- A total relation supported on a carrier; preservation concerns every pair
of images. No choice of a single image is part of this structure. -/
structure TotalStrongMultimap (carrier : α → Prop)
    (edge relation : α → α → Prop) : Prop where
  supported : ∀ {x u}, relation x u → carrier x ∧ carrier u
  total : ∀ x, carrier x → ∃ u, relation x u
  preserves : ∀ {x y u v}, edge x y → relation x u → relation y v → edge u v

namespace TotalStrongMultimap

variable {carrier : α → Prop} {edge relation : α → α → Prop}
    (h : TotalStrongMultimap carrier edge relation)
include h

/-- Adjacent vertices have disjoint fibers in a loopless graph. -/
theorem disjoint_of_edge (loopless : ∀ x, ¬edge x x)
    {x y u : α} (e : edge x y) (hx : relation x u) (hy : relation y u) : False :=
  loopless u (h.preserves e hx hy)

/-- Fixed markers whose common outgoing neighborhood is a sort force that
sort to be closed under every image of the multimap. -/
theorem preserves_sort {p q : α} {sort : α → Prop}
    (hp : relation p p) (hq : relation q q)
    (detect : ∀ x, carrier x → (edge p x ∧ edge q x ↔ sort x))
    {x y : α} (hx : sort x) (hxy : relation x y) : sort y := by
  obtain ⟨cx, cy⟩ := h.supported hxy
  obtain ⟨px, qx⟩ := (detect x cx).mpr hx
  exact (detect y cy).mp ⟨h.preserves px hp hxy, h.preserves qx hq hxy⟩

end TotalStrongMultimap
end OpenTuring.Graph
