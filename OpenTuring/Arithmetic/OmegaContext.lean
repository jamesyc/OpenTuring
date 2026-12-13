module
public import OpenTuring.SetTheory.Membership.Context
public import OpenTuring.Logic.Expanded
public import OpenTuring.SetTheory.Arithmetic.Internal

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

open OpenTuring.SetTheory.Membership

variable {V : Type u}

/-- Membership operations and an internal natural-number object supplied by a
base. The class does not demand a projection to any named set theory. -/
class GuardedArithmeticBase (E : V → V → Prop) (base : Prop) : Prop where
  operations : base → Nonempty V → Operations E
  omega_exists : base → Nonempty V → ∃ w, OpenTuring.SetTheory.Arithmetic.Omega E w

/-- Explicit capabilities are themselves a valid base. -/
instance {E : V → V → Prop} :
    GuardedArithmeticBase E (Operations E ∧ ∃ w, OpenTuring.SetTheory.Arithmetic.Omega E w) :=
  ⟨fun h _ => h.1, fun h _ => h.2⟩

/-- A base and independent Separation/Replacement languages. The defaults give
the full expanded-language specialization used by the square-based reading. -/
abbrev GuardedArithmeticModel (E G : V → V → Prop) (base : Prop)
    (separationLanguage : (V → V → Prop) → Prop := Binary E G)
    (replacementLanguage : (V → V → Prop) → Prop := separationLanguage) :=
  ModelWithSchemas base E separationLanguage replacementLanguage

namespace GuardedArithmeticModel

variable {E G : V → V → Prop} {base : Prop}

/-- Restrict independently supplied schemas to the full expanded language only
when both inclusions are available. A selected schema family alone is not
silently promoted to the full square-context contract. -/
theorem fullSchemas {S R : (V → V → Prop) → Prop}
    (h : GuardedArithmeticModel E G base S R)
    (separationIncluded : ∀ r, Binary E G r → S r)
    (replacementIncluded : ∀ r, Binary E G r → R r) : GuardedArithmeticModel E G base :=
  h.restrict separationIncluded replacementIncluded

end GuardedArithmeticModel
end OpenTuring.Logic.FirstOrder.Expanded
