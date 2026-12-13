module
import OpenTuring.Theory.Berkeley.Sentence

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.Berkeley.ZF
  OpenTuring.Theory.Berkeley.AxiomSemantics OpenTuring.SetTheory.Square.FromClassModel

open OpenTuring.Theory.Berkeley

example : OpenTuring.Logic.Membership.Closed berkeleyAxiom := berkeleyAxiom_closed
