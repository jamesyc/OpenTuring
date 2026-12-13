module
public import OpenTuring.Theory.Berkeley.Extension
public import OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.Berkeley

/-- ZF with the displayed Berkeley sentence. No choice axiom is added. -/
def zfBerkeley : OpenTuring.Logic.Membership.Theory := OpenTuring.Theory.Berkeley.Membership.withBerkeley OpenTuring.Theory.ZF.Axiom

end OpenTuring.Theory.Berkeley
