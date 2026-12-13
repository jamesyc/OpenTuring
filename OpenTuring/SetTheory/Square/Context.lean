module
public import OpenTuring.SetTheory.Square.SquareParameters
public import OpenTuring.SetTheory.Membership.Context

open OpenTuring.Logic.Membership
@[expose] public section

universe u v

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations OpenTuring.Logic.FirstOrder

variable {A : Type u} {Point : Type v} {M : Algebra A} {S : SquareRepresentation M Point}

/-- Binary predicates in the represented language, with finitely many point parameters. -/
def BinaryFormula (S : SquareRepresentation M Point) (r : Point → Point → Prop) : Prop :=
  ∃ (params : List Point) (p : RelationFormula A), p.Bound (params.length + 2) ∧
    ∀ x y, RelationFormula.eval S p (parameterEnv params x y) ↔ r x y

/-- A represented membership universe with set operations and schemas for the
relations expressible in its square. Choice is a separate capability. -/
structure SquareContext (M : Algebra A) (Point : Type v) where
  square : SquareRepresentation M Point
  operations : OpenTuring.SetTheory.Membership.Operations (square.rel (M.constant .E))
  schemas : OpenTuring.SetTheory.Membership.Schemas (square.rel (M.constant .E)) (BinaryFormula square)
  subsetRel : ∀ a b, square.rel (M.constant .T) a b ↔
    ∀ x, square.rel (M.constant .E) x a → square.rel (M.constant .E) x b

abbrev SquareContext.mem (N : SquareContext M Point) := N.square.rel (M.constant .E)

/-- A represented universe together with the explicit internal Choice capability. -/
structure SetContextWithChoice (M : Algebra A) (Point : Type v) extends SquareContext M Point where
  choiceSet : OpenTuring.SetTheory.Membership.ChoiceFunctions (square.rel (M.constant .E))


instance : Coe (SetContextWithChoice M Point) (SquareContext M Point) := ⟨SetContextWithChoice.toSquareContext⟩

def SquareContext.withChoice (N : SquareContext M Point)
    (choice : OpenTuring.SetTheory.Membership.ChoiceFunctions N.mem) : SetContextWithChoice M Point := ⟨N, choice⟩


end OpenTuring.SquareRepresentation
