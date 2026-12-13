module
public import OpenTuring.Calculus.RelationEquations.ClassAlgebra

open OpenTuring.Logic.Membership
@[expose] public section

universe u

namespace OpenTuring.Logic.FirstOrder.Expanded

open OpenTuring.SquareRepresentation OpenTuring.SetTheory.Membership

variable {V : Type u}

/-- Read represented relations using explicit membership operations and the
schemas admitted by the expanded language. No named theory or Choice is assumed. -/
noncomputable def squareContext {E G : V → V → Prop} (operations : Operations E)
    (schemas : Schemas E (Binary E G)) :
    SquareContext (ClassRelation.algebra E G) V := by
  let p := Classical.choice operations.inhabited
  have included : ∀ r, BinaryFormula (ClassRelation.square E G) r → Binary E G r := by
    rintro r ⟨params, phi, scope, meaning⟩
    exact (ClassRelation.binary_class phi params p scope).congr meaning
  exact {
    square := ClassRelation.square E G
    operations := operations
    schemas := schemas.restrict included included
    subsetRel := fun _ _ => Iff.rfl
  }

end OpenTuring.Logic.FirstOrder.Expanded
