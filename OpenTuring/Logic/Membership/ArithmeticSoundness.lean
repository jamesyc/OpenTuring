module
public import OpenTuring.Logic.Membership.TheorySemantics
@[expose] public section

namespace OpenTuring.Logic.Membership

universe u v w

/-- An arithmetic syntax with standard semantics and a chosen assignment space in
membership structures. The assignment space may select a subdomain, carry a marker,
or represent values by tuples or equivalence classes. No set-theoretic domain is
selected by this interface. -/
structure ArithmeticReading (S : Type v) where
  closed : S → Prop
  standard : S → (Nat → Nat) → Prop
  Assignment : (V : Type u) → (V → V → Prop) → Type w
  internal : S → {V : Type u} → {E : V → V → Prop} → Assignment V E → Prop

namespace ArithmeticReading

/-- A reading on an explicitly chosen subdomain. More general readings can supply
their assignment space directly. -/
def ofDomain {S : Type v} (closed : S → Prop) (standard : S → (Nat → Nat) → Prop)
    (domain : {V : Type u} → (V → V → Prop) → V → Prop)
    (internal : S → {V : Type u} → (V → V → Prop) → (Nat → V) → Prop) :
    ArithmeticReading S where
  closed := closed
  standard := standard
  Assignment V E := Nat → {x : V // domain E x}
  internal := fun p {_V} {E} env => internal p E (fun i => (env i).val)

variable {S : Type v} (R : ArithmeticReading.{u, v, w} S) (T : Theory)

def Represents (φ : S) (ψ : Formula) : Prop :=
  Closed ψ ∧ ∀ (V : Type u) (E : V → V → Prop), Nonempty V → T.AssignmentValid E →
    ∀ s (env : R.Assignment V E), eval E ψ s ↔ R.internal φ env

def Sound : Prop := ∀ φ, R.closed φ → ∀ ψ, R.Represents T φ ψ →
  T.Derives ψ → ∀ s, R.standard φ s

/-- A representation valid in every model of the base is valid in every extension. -/
theorem Represents.extension {U : Theory} {φ : S} {ψ : Formula} (h : R.Represents T φ ψ)
    (included : ∀ p, T p → U p) : R.Represents U φ ψ :=
  ⟨h.1, fun V E inh model => h.2 V E inh (fun p hp => model p (included p hp))⟩

end ArithmeticReading
end OpenTuring.Logic.Membership
