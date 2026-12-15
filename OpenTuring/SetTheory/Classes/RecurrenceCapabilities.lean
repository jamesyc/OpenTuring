module
public import OpenTuring.SetTheory.Classes.RecurrentPatternSyntax

/-! Two independent capabilities for represented classes. Ordinary set
Separation and Replacement remain in the existing square context. Class
comprehension and coherent ordinal recurrence are stated separately, so a
client can supply actual constructions from its own theory. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def ClassComprehension : Prop :=
  ∀r : V → V → Prop, BinaryFormula N.square r →
    ∃a : A, ∀x y, N.square.rel a x y ↔ r x y

def RecurrentTrace (b trace : A) : Prop :=
  ∀domain beta : V, Ordinal N.mem beta →
    ∃index : V, Ordinal N.mem index ∧ N.mem beta index ∧
      ∀x, N.mem x domain → (N.square.rel trace x x ↔ N.square.rel b x index)

def CoherentRecurrence : Prop := ∀b : A, ∃trace : A, N.RecurrentTrace b trace

namespace ClassComprehension
variable {N}

theorem withParameters (closed : N.ClassComprehension) (parameters : List V)
    {p : (Nat → V) → Prop} (defined : N.square.Definable (parameters.length+2) p) :
    ∃a : A, ∀x y, N.square.rel a x y ↔ p (parameterEnv parameters x y) := by
  obtain ⟨formula,bound,meaning⟩ := defined
  exact closed _ ⟨parameters,formula,bound,fun x y => meaning (parameterEnv parameters x y)⟩

theorem binary (closed : N.ClassComprehension) {r : V → V → Prop}
    (defined : N.square.Definable 2 (fun env => r (env 0) (env 1))) :
    ∃a : A, ∀x y, N.square.rel a x y ↔ r x y := by
  obtain ⟨formula,bound,meaning⟩ := defined
  exact closed r ⟨[],formula,bound,fun x y => meaning (parameterEnv [] x y)⟩

theorem unary (closed : N.ClassComprehension) {p : V → Prop}
    (defined : N.square.Definable 2 (fun env => p (env 0))) :
    ∃a : A, ∀x, N.square.rel a x x ↔ p x := by
  obtain ⟨a,meaning⟩ := closed.binary (r := fun x _ => p x) defined
  exact ⟨a,fun x => meaning x x⟩

end ClassComprehension
end OpenTuring.SquareRepresentation.SquareContext
