module
public import OpenTuring.Calculus.Applicative.FirstOrder.Language
public import OpenTuring.Calculus.Applicative.BooleanTester

/-! Fixed first-order terms for the two Boolean values produced by the
split-algebra construction. This supplies literal predicate templates;
no Boolean constants or extra algebraic axioms are introduced. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder
namespace Syntax
variable {ξ : Type u} {n : Nat}

def signature : Splitting.Signature (Semiterm language ξ n) where
  tester := tester
  constant := constant
  substitution := substitution
  app := app
  argument := argument

def truth : Semiterm language ξ n := BooleanTester.splitTruth signature eye

def falsity : Semiterm language ξ n :=
  BooleanTester.splitFalsity signature eye (constant eye)

theorem truth_value {A : Type v} (s : Operations A) (R : A → A → Prop)
    (bound : Fin n → A) (free : ξ → A) :
    truth.val (s := structureOf s R) bound free =
      BooleanTester.splitTruth s.toSignature (Splitting.eye s.toSignature) := rfl

theorem falsity_value {A : Type v} (s : Operations A) (R : A → A → Prop)
    (bound : Fin n → A) (free : ξ → A) :
    falsity.val (s := structureOf s R) bound free =
      BooleanTester.splitFalsity s.toSignature (Splitting.eye s.toSignature)
        (Splitting.K s.toSignature (Splitting.eye s.toSignature)) := rfl

end Syntax
end OpenTuring.Calculus.Applicative.FirstOrder
