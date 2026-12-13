module
import OpenTuring.Logic.Membership
import OpenTuring.Logic.Completeness
import OpenTuring.Arithmetic.SigmaSyntax

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.Axioms.Semantics

example (T : Theory) (p : Formula) : OpenTuring.Logic.Membership.Theory.Consistent (OpenTuring.Logic.AxiomSet.adjoin T p) ↔ ¬ T.Derives (Neg p) :=
  Theory.consistent_adjoin_iff_not_derives_neg
