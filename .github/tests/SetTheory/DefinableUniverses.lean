module
import OpenTuring.SetTheory.SetModel

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.SetTheory.Classes.ActiveDomain OpenTuring.SetTheory.Rank.StageGrowth

open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
universe u v

-- Building formulas and set operations preserves independent carrier universes.
example {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V) (r : A) :
    N.square.Definable 2 (fun s => N.square.rel r (s 0) (s 1)) :=
  Definable.atom r (by decide) (by decide)

example {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V) (a b x : V) :
    N.mem x (N.operations.pairs.pair a b) ↔ x = a ∨ x = b :=
  N.operations.pairs.mem_pair a b x
