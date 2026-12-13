module
import OpenTuring.Theory.I3.Extension

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels OpenTuring.Theory.I3.Model

open OpenTuring.Logic.Membership

example (base : Theory) (p : Formula) :
    OpenTuring.Theory.I3.Membership.withI3 base p = (base p ∨ p = OpenTuring.Theory.I3.i3Axiom) := rfl
