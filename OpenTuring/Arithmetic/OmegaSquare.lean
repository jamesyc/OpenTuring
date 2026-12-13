module
public import OpenTuring.Arithmetic.OmegaContext
public import OpenTuring.SetTheory.Square.FromClassModel

@[expose] public section
namespace OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SquareRepresentation OpenTuring.SetTheory.Membership
namespace GuardedArithmeticModel
variable {V : Type u} {E G : V → V → Prop} {base : Prop}
variable [GuardedArithmeticBase E base]

/-- Construct the square for the full-language specialization. More restricted
models first supply the explicit inclusions required by `fullSchemas`. -/
noncomputable def squareContext (h : GuardedArithmeticModel E G base) (inhabited : Nonempty V) :
    SquareContext (ClassRelation.algebra E G) V :=
  Expanded.squareContext (GuardedArithmeticBase.operations h.ordinary inhabited) h.schemas

end GuardedArithmeticModel
end OpenTuring.Logic.FirstOrder.Expanded
