module
import OpenTuring.Theory.I0.Membership
import OpenTuring.Theory.I3.Extension
import OpenTuring.Theory.Berkeley.Extension

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I0.ZF OpenTuring.Theory.I3.ZF OpenTuring.Theory.Berkeley.ZF

example (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Theory.I0.Membership.withI0
    (OpenTuring.Theory.I3.Membership.withI3 (OpenTuring.Theory.Berkeley.Membership.withBerkeley base))
