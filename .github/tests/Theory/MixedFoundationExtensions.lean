module
import OpenTuring.Theory.I0.Extension
import OpenTuring.Theory.I3.Foundation
import OpenTuring.Theory.Berkeley.Foundation

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I0.ZF OpenTuring.Theory.I3.ZF OpenTuring.Theory.Berkeley.ZF

open FFL.FirstOrder

example (base : SetTheory) : SetTheory :=
  OpenTuring.Theory.I0.Foundation.withI0
    (OpenTuring.Theory.I3.Foundation.withI3 (OpenTuring.Theory.Berkeley.Foundation.withBerkeley base))
