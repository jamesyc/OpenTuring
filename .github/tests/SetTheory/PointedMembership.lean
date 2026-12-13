module
import OpenTuring.SetTheory.Choice.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.I3.Model OpenTuring.Theory.ZF.Axioms OpenTuring.SetTheory.Choice.DependentChoice

open OpenTuring.Logic.Membership

example (base : Theory) {V : Type u} (E : V → V → Prop) :
    (OpenTuring.SetTheory.Choice.Membership.withPointedDC base).AssignmentValid E ↔
      base.AssignmentValid E ∧ ∀ env, eval E OpenTuring.SetTheory.Choice.Membership.pointedDCAxiom env :=
  Theory.assignmentValid_adjoin_iff base OpenTuring.SetTheory.Choice.Membership.pointedDCAxiom E
