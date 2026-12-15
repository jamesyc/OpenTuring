module
public import OpenTuring.SetTheory.Membership.Context

/-! Closure inside a membership structure. The candidates quantified here are
internal sets; no external powerset or standard finiteness assumption enters
the definition or its induction principle. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

def RelationClosed (E R : V → V → Prop) (a : V) : Prop :=
  ∀ x y, E x a → R x y → E y a

/-- Intersection of all internal closed sets containing the seed set. -/
def Generated (E R : V → V → Prop) (seed closure : V) : Prop :=
  ∀ x, E x closure ↔ ∀ a, Subset E seed a → RelationClosed E R a → E x a

namespace Generated
variable {seed closure : V} (h : Generated E R seed closure)
include h

theorem includes : Subset E seed closure :=
  fun x hx => (h x).mpr (fun _ contains _ => contains x hx)

theorem closed : RelationClosed E R closure := by
  intro x y hx step
  apply (h y).mpr
  intro a contains closed
  exact closed x y ((h x).mp hx a contains closed) step

theorem least {a : V} (contains : Subset E seed a) (closed : RelationClosed E R a) :
    Subset E closure a := fun x hx => (h x).mp hx a contains closed

/-- Induction concerns an internal set, using its intersection with the closure. -/
theorem induction
    (intersections : ∀ a b, ∃ c, ∀ x, E x c ↔ E x a ∧ E x b)
    {a : V} (base : Subset E seed a)
    (step : ∀ x y, E x closure → E x a → R x y → E y a) : Subset E closure a := by
  obtain ⟨both, spec⟩ := intersections closure a
  have contains : Subset E seed both := fun x hx =>
    (spec x).mpr ⟨h.includes x hx, base x hx⟩
  have closed : RelationClosed E R both := by
    intro x y hx relation
    obtain ⟨first, second⟩ := (spec x).mp hx
    exact (spec y).mpr ⟨h.closed x y first relation, step x y first second relation⟩
  exact fun x hx => ((spec x).mp (h.least contains closed x hx)).2

end Generated
end OpenTuring.SetTheory.Membership
