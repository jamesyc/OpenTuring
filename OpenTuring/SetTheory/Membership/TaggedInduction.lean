module

public section
namespace OpenTuring.SetTheory.Membership

/-- Simultaneous induction on a least family of internal sets. The tag change
need not be cyclic. Only the intersections with the induction property must be
represented; there is no induction on external paths or on the tags. -/
theorem tagged_induction {V : Type u} {Tag : Type v} (E : V → V → Prop)
    (base : V → Prop) (edge : V → V → Prop) (start : Tag) (next : Tag → Tag) (holds : V → Tag → Prop)
    (first : ∀ {x}, base x → holds x start)
    (step : ∀ {x y t}, edge x y → holds x t → holds y (next t))
    (least : ∀ {sets : Tag → V}, (∀ x, base x → E x (sets start)) →
      (∀ x y, edge x y → ∀ t, E x (sets t) → E y (sets (next t))) →
      ∀ {x t}, holds x t → E x (sets t))
    (P : V → Tag → Prop) (represented : ∀ t, ∃ a, ∀ x, E x a ↔ holds x t ∧ P x t)
    (seed : ∀ x, base x → P x start)
    (advance : ∀ x y t, edge x y → holds x t → P x t → P y (next t))
    (x : V) (t : Tag) (hx : holds x t) : P x t := by
  let sets := fun t => (represented t).choose
  have spec (y : V) (i : Tag) : E y (sets i) ↔ holds y i ∧ P y i :=
    (represented i).choose_spec y
  apply ((spec x t).mp (least (sets := sets) ?_ ?_ hx)).2
  · exact fun y hy => (spec y start).mpr ⟨first hy, seed y hy⟩
  · intro a b rel i ha
    obtain ⟨tagged, property⟩ := (spec a i).mp ha
    exact (spec b (next i)).mpr ⟨step rel tagged, advance a b i rel tagged property⟩

end OpenTuring.SetTheory.Membership
