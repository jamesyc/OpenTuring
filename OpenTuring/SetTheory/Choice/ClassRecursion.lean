module
public import OpenTuring.SetTheory.Recursion.BoundedSelection
public import OpenTuring.SetTheory.Order.WellOrdering

open OpenTuring.Logic.Membership

/-! Set-length recursion with arbitrary total definable choices, using internal AC. -/
@[expose] public section

namespace OpenTuring.SquareRepresentation.SquareContext.ClassUpdate

open OpenTuring.Calculus.RelationEquations OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A} {N : SquareContext M V} (U : ClassUpdate N)

/-- Internal Choice supplies the required well-orders from its internal AC. -/
theorem class_recursion_exists (choice : OpenTuring.SetTheory.Membership.ChoiceFunctions N.mem) {w : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w) (regular : N.Regular) :
    ∃ graph, OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, OpenTuring.SetTheory.Membership.Restricts N.mem graph i prior ∧
        OpenTuring.SetTheory.Arithmetic.At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular (fun _ stage _ => N.wellOrdering choice stage)

end OpenTuring.SquareRepresentation.SquareContext.ClassUpdate
