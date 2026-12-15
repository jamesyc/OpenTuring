module
import OpenTuring.SetTheory.Square.FromClassModel

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.Membership.ZFC

open OpenTuring.Logic.FirstOrder.Expanded OpenTuring.SetTheory.Membership OpenTuring.SquareRepresentation

universe u v
noncomputable section

-- The semantic adapter accepts a carrier in any universe with explicit capabilities.
example {V : Type u} {E G : V → V → Prop} (operations : Operations E)
    (schemas : Schemas E (Binary E G)) :
    SquareContext (ClassRelation.algebra E G) V := squareContext operations schemas

-- Algebra labels and represented points are independent universe parameters.
example {A : Type u} {Point : Type v} (M : OpenTuring.Calculus.RelationEquations.Algebra A)
    (S : OpenTuring.SquareRepresentation M Point) :
    A → Point → Point → Prop := S.rel
