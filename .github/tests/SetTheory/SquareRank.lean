module
import OpenTuring.SetTheory.Square.MembershipSchemas
import OpenTuring.SetTheory.Membership.RankStep

open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation OpenTuring.SetTheory.Membership

example {A V : Type} {M : Algebra A} (N : SquareContext M V) (graph : V) :
    ∃ stage, AllPowers N.mem graph stage :=
  allPowers_exists N.operations N.pureSchemas.replacement graph
