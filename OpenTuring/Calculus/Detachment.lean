module
public import Std

/-! Closure under an arbitrary binary implication constructor.

The header lemmas are useful when a proof enumerator temporarily stores
`imp seed x` without claiming that this extra stored value is derivable.
Neither the syntax nor the seed is tied to a particular machine or theory.
-/
@[expose] public section

namespace OpenTuring.Calculus.Detachment

universe u v
variable {α : Type u} {β : Type v}

inductive Derived (imp : α → α → α) (basis : α → Prop) : α → Prop where
  | base {x} : basis x → Derived imp basis x
  | mp {x y} : Derived imp basis (imp x y) → Derived imp basis x → Derived imp basis y

namespace Derived

variable {imp : α → α → α} {basis : α → Prop}

theorem sound {valid : α → Prop}
    (base_valid : ∀ {x}, basis x → valid x)
    (mp_valid : ∀ {x y}, valid (imp x y) → valid x → valid y)
    {x : α} (h : Derived imp basis x) : valid x := by
  induction h with
  | base h => exact base_valid h
  | mp _ _ ih₁ ih₂ => exact mp_valid ih₁ ih₂

theorem mono {larger : α → Prop} (inclusion : ∀ {x}, basis x → larger x)
    {x : α} (h : Derived imp basis x) : Derived imp larger x :=
  h.sound (fun h => .base (inclusion h)) (fun h₁ h₂ => .mp h₁ h₂)

theorem map {imp' : β → β → β} {basis' : β → Prop} (f : α → β)
    (map_imp : ∀ x y, f (imp x y) = imp' (f x) (f y))
    (map_basis : ∀ {x}, basis x → basis' (f x))
    {x : α} (h : Derived imp basis x) : Derived imp' basis' (f x) := by
  induction h with
  | base h => exact .base (map_basis h)
  | mp _ _ ih₁ ih₂ => exact .mp (by simpa only [map_imp] using ih₁) ih₂

end Derived

/-- A stored item is a derivable value with zero or more administrative headers. -/
inductive Safe (imp : α → α → α) (seed : α) (proved : α → Prop) : α → Prop where
  | proof {x} : proved x → Safe imp seed proved x
  | header {x} : Safe imp seed proved x → Safe imp seed proved (imp seed x)

namespace Safe

variable {imp : α → α → α} {seed : α} {proved : α → Prop}

theorem cases_iff (x : α) :
    Safe imp seed proved x ↔
      proved x ∨ ∃ y, x = imp seed y ∧ Safe imp seed proved y := by
  constructor
  · intro h
    cases h with
    | proof h => exact Or.inl h
    | header h => exact Or.inr ⟨_, rfl, h⟩
  · rintro (h | ⟨y, rfl, h⟩)
    · exact .proof h
    · exact .header h

/-- A syntactic class disjoint from headers contains only genuinely proved items. -/
theorem proved_of_atomic {atomic : α → Prop}
    (no_header : ∀ x, ¬atomic (imp seed x))
    {x : α} (safe : Safe imp seed proved x) (atom : atomic x) : proved x := by
  rcases (cases_iff x).mp safe with h | ⟨y, rfl, _⟩
  · exact h
  · exact False.elim (no_header y atom)

/-- Detachment remains sound for stored headers if derivable implications have
atomic antecedents. Injectivity prevents administrative headers from being
mistaken for an implication with a different antecedent or consequent. -/
theorem mp {atomic : α → Prop}
    (injective : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d)
    (no_header : ∀ x, ¬atomic (imp seed x))
    (antecedent_atomic : ∀ {a b}, proved (imp a b) → atomic a)
    (detach : ∀ {a b}, proved (imp a b) → proved a → proved b)
    {a b : α} (conditional : Safe imp seed proved (imp a b))
    (antecedent : Safe imp seed proved a) : Safe imp seed proved b := by
  rcases (cases_iff _).mp conditional with h | ⟨c, h, safe⟩
  · exact .proof (detach h (antecedent.proved_of_atomic no_header (antecedent_atomic h)))
  · have eq := (injective h).2
    exact eq.symm ▸ safe

end Safe
end OpenTuring.Calculus.Detachment
