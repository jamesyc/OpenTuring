module
public import OpenTuring.SetTheory.Definable
public import OpenTuring.SetTheory.Membership.Formulas
@[expose] public section

universe u v

namespace OpenTuring.SquareRepresentation.SquareContext

open OpenTuring.Calculus.RelationEquations OpenTuring.SetTheory.Membership

theorem pureSchemas {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V) :
    Schemas N.mem (PureBinary N.mem) := by
  have included : ∀ r, PureBinary N.mem r → BinaryFormula N.square r := by
    rintro r ⟨params, p, bound, meaning⟩
    exact ⟨params, RelationFormula.liftMembership (M.constant .E) p,
      (RelationFormula.liftMembership_bound _ _ _).mpr bound,
      fun x y => (RelationFormula.liftMembership_eval _ _ _).trans
        (meaning _ (parameterEnv_agrees params x y))⟩
  exact N.schemas.restrict included included

end OpenTuring.SquareRepresentation.SquareContext
