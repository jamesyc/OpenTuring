module
import OpenTuring.Calculus.CGB2.Semantics.RelationCompiler

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.ZF.Basic
  OpenTuring.Logic.Membership.Foundation.Semantics.ToSource
  OpenTuring.Calculus.CGB2.Semantics.FoundationRelationCompiler

open OpenTuring.Calculus.CGB2.Semantics

example {V : Type} (mem R : V → V → Prop) (defined : DefRel mem R) :
    ∃ (p : OpenTuring.Calculus.CGB2.Primitive.Formula) (s : Nat → V),
      ∀ t, (∀ i, 2 ≤ i → t i = s i) → (Holds mem t p.code ↔ R (t 1) (t 0)) :=
  matrix_of_defRel defined
