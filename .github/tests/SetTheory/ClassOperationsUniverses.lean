module
import OpenTuring.SetTheory.Rank.LocalElementarity
import OpenTuring.SetTheory.Forcing.GenericOrder
import OpenTuring.SetTheory.Classes.TruthRecursion

open OpenTuring
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
universe u v

-- A local relation algebra can become the label algebra of another square,
-- while retaining the original point universe through its active subtype.
example {A : Type u} {V : Type v} {M : Algebra A} (S : SquareRepresentation M V)
    (laws : M.Models Manifest.preceding) (closed : S.LocalClosure) :
    Nonempty (QuasiProjections (LocalRelation.square laws closed)) :=
  localProjections laws closed

-- Countability is carried by a listing, independently of the carrier universe.
example {A : Type u} {V : Type v} {M : Algebra A} (N : SetContextWithChoice M V)
    (listing : OpenTuring.Logic.FirstOrder.Expanded.Listing V) :
    Nonempty (SetContextWithChoice.GenericOrder N) :=
  N.generic_exists listing

example {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)
    (input : SquareContext.TruthInput V) :
    N.ReadsTruthKey (N.truthKey input) input :=
  N.reads_truthKey input
