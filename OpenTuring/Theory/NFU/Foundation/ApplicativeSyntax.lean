module
public import OpenTuring.Theory.NFU.Foundation.Syntax
public import OpenTuring.Calculus.Applicative.FirstOrder.BooleanTerms
public import OpenTuring.FirstOrder.FormulaInterpretation.Semantics

/-! Literal Boolean-membership interpretation into the finite applicative
language. Equality is its congruence predicate, sethood asserts two-valued
application, and membership includes the sethood guard. The formulas are
fixed syntax, independent of any selected Boolean tester or set model. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder

/-- Every application value of this object is one of the two fixed values. -/
def setBody : Semisentence Calculus.Applicative.FirstOrder.language 1 :=
  ∀¹ (Calculus.Applicative.FirstOrder.Syntax.related (Calculus.Applicative.FirstOrder.Syntax.app (.bvar 1) (.bvar 0)) Calculus.Applicative.FirstOrder.Syntax.truth ⋎
    Calculus.Applicative.FirstOrder.Syntax.related (Calculus.Applicative.FirstOrder.Syntax.app (.bvar 1) (.bvar 0)) Calculus.Applicative.FirstOrder.Syntax.falsity)

/-- The two bound slots are item and container, in that order. -/
def memberBody : Semisentence Calculus.Applicative.FirstOrder.language 2 :=
  (Rew.embSubsts ![(.bvar 1 : Semiterm Calculus.Applicative.FirstOrder.language Empty 2)] ▹ setBody) ⋏
    Calculus.Applicative.FirstOrder.Syntax.related (Calculus.Applicative.FirstOrder.Syntax.app (.bvar 1) (.bvar 0)) Calculus.Applicative.FirstOrder.Syntax.truth

def interpretation : OpenTuring.FirstOrder.FormulaInterpretation language Calculus.Applicative.FirstOrder.language where
  terms.function symbol := Empty.elim symbol
  relation {arity} symbol := match (show RelationSymbol arity from symbol) with
    | .equal => Calculus.Applicative.FirstOrder.Syntax.related (.bvar 0) (.bvar 1)
    | .member => memberBody
    | .set => setBody

variable {A : Type u} (s : Calculus.Applicative.FirstOrder.Operations A) (R : A → A → Prop)

/-- Semantic description on raw representatives, before quotienting. -/
def RawSet (f : A) : Prop :=
  ∀ x, R (s.app f x)
      (OpenTuring.Calculus.Applicative.BooleanTester.splitTruth s.toSignature
        (OpenTuring.Calculus.Applicative.Splitting.eye s.toSignature)) ∨
    R (s.app f x)
      (OpenTuring.Calculus.Applicative.BooleanTester.splitFalsity s.toSignature
        (OpenTuring.Calculus.Applicative.Splitting.eye s.toSignature)
        (OpenTuring.Calculus.Applicative.Splitting.K s.toSignature
          (OpenTuring.Calculus.Applicative.Splitting.eye s.toSignature)))

theorem setBody_value (env : Fin 1 → A) :
    letI := Calculus.Applicative.FirstOrder.structureOf s R
    A ⊧/env setBody ↔ RawSet s R (env 0) := by
  let := Calculus.Applicative.FirstOrder.structureOf s R
  change (∀ x, _) ↔ _
  simp [setBody,Calculus.Applicative.FirstOrder.Syntax.related,Calculus.Applicative.FirstOrder.Syntax.app,
    Calculus.Applicative.FirstOrder.Syntax.truth_value,Calculus.Applicative.FirstOrder.Syntax.falsity_value,RawSet] <;> rfl

theorem memberBody_value (env : Fin 2 → A) :
    letI := Calculus.Applicative.FirstOrder.structureOf s R
    A ⊧/env memberBody ↔ RawSet s R (env 1) ∧
      R (s.app (env 1) (env 0))
        (OpenTuring.Calculus.Applicative.BooleanTester.splitTruth s.toSignature
          (OpenTuring.Calculus.Applicative.Splitting.eye s.toSignature)) := by
  let := Calculus.Applicative.FirstOrder.structureOf s R
  change (A ⊧/env (Rew.embSubsts ![(.bvar 1 : Semiterm Calculus.Applicative.FirstOrder.language Empty 2)] ▹ setBody)) ∧
      (A ⊧/env (Calculus.Applicative.FirstOrder.Syntax.related (Calculus.Applicative.FirstOrder.Syntax.app (.bvar 1) (.bvar 0)) Calculus.Applicative.FirstOrder.Syntax.truth)) ↔ _
  rw [Semiformula.eval_embSubsts]
  change (A ⊧/(![env 1]) setBody) ∧ _ ↔ _
  rw [setBody_value s R]
  rfl

end OpenTuring.Theory.NFU.Foundation.Applicative
