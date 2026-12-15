module
public import OpenTuring.SetTheory.Membership.Closure
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Natural classes defined by adjoining a fresh element. These definitions
are internal to a membership structure. They do not identify internally finite
sets with externally finite Lean types or assume an infinity principle. -/
@[expose] public section

namespace OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

def SuccessorMember (E : V → V → Prop) (n a : V) : Prop :=
  ∃ b, E b n ∧ ∃ x, ¬E x b ∧ Adjoin E b x a

/-- The successor class consists of all fresh one-element extensions. -/
def Successor (E : V → V → Prop) (n result : V) : Prop :=
  ∀ a, E a result ↔ SuccessorMember E n a

/-- Closure and set induction for the natural classes beginning at `zero`. -/
structure NaturalClasses (E : V → V → Prop) (zero domain : V) : Prop where
  zero_mem : E zero domain
  successor_mem : ∀ n next, E n domain → Successor E n next → E next domain
  induction : ∀ a, E zero a →
    (∀ n next, E n domain → E n a → Successor E n next → E next a) →
    Subset E domain a

def Finite (E : V → V → Prop) (domain a : V) : Prop :=
  ∃ n, E n domain ∧ E a n

theorem Successor.unique (extensional : Extensional E) {n a b : V}
    (first : Successor E n a) (second : Successor E n b) : a = b :=
  extensional a b (fun x => (first x).trans (second x).symm)

theorem Successor.empty_not_mem {n next empty : V} (successor : Successor E n next)
    (emptySpec : Empty E empty) : ¬E empty next := by
  intro member
  obtain ⟨a, _, x, _, extension⟩ := (successor empty).mp member
  exact emptySpec x ((extension x).mpr (.inr rfl))

theorem Successor.ne_zero {n next empty zero : V} (successor : Successor E n next)
    (emptySpec : Empty E empty) (zeroSpec : Pair E empty empty zero) : next ≠ zero := by
  intro same
  exact successor.empty_not_mem emptySpec (same ▸ (zeroSpec empty).mpr (.inl rfl))

end OpenTuring.SetTheory.FiniteCardinal
