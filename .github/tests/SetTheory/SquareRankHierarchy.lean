module
import OpenTuring.SetTheory.Order.Cardinal
import OpenTuring.SetTheory.Recursion.BoundedSelection
import OpenTuring.SetTheory.Square.SquareAxioms

open OpenTuring.Logic.Membership

open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Arithmetic (At FunctionOn Omega)

variable {A V : Type} {M : Algebra A}

/-- A square with no Choice field can build the hierarchy at any internal ordinal. -/
example (N : SquareContext M V) {height : V} (ordinal : OpenTuring.SetTheory.Membership.Ordinal N.mem height) :
    ∃ stage, N.Rank height stage := N.rank_exists ordinal

example (N : SquareContext M V) (a r : V) (order : OpenTuring.SetTheory.Membership.WellOrderOn N.mem (At N.mem r) a) :
    ∃ height, N.Cardinal a height := N.cardinal_exists_of_wellOrder a r order

example (N : SquareContext M V) (U : SquareContext.ClassUpdate N) {w : V}
    (omega : Omega N.mem w) (regular : N.Regular)
    (orders : ∀ h s, N.Rank h s → ∃ r, OpenTuring.SetTheory.Membership.WellOrderOn N.mem (At N.mem r) s) :
    ∃ graph, FunctionOn N.mem graph U.domain ∧
      ∀ i, N.mem i U.domain → ∃ prior value, OpenTuring.SetTheory.Membership.Restricts N.mem graph i prior ∧
        At N.mem graph i value ∧ U.choices U.key i prior value :=
  U.class_recursion_of_wellOrdering omega regular orders

example (N : NamedModel M V) {height a b : V}
    (left : N.Rank height a) (right : N.Rank height b) : a = b :=
  N.rank_unique left right

example (N : SetContextWithChoice M V) : OpenTuring.SquareRepresentation M V := N.toSquareContext.square
