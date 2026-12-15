module
import OpenTuring.SetTheory.Classes.Preparation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Semantics OpenTuring.Theory.NFU.Semantics
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.Theory.ZF.Axioms

open OpenTuring.SquareRepresentation OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

example (closed : N.ClassComprehension) {host before q : A}
    (hostClosed : N.OrdinalClosedClass host) (order : N.ClassWellOrder host before)
    {w n palette : V} (omega : Omega N.mem w) (partition : N.PartitionProperty (N.succ n))
    (bounded : ∀u, Ordinal N.mem u → ∃bound, ∀z, N.square.rel q u z → N.mem z bound) :
    ∃delta, Ordinal N.mem delta ∧ delta ≠ N.empty ∧
      ∀f table, N.square.rel host f f → N.GraphFunction f →
        N.square.rel host table table → N.GraphFunction table →
          N.GoodPreparation host q w n palette delta f table :=
  N.preparation closed hostClosed order omega partition bounded
