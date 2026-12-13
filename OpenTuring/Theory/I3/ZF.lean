module
public import OpenTuring.Theory.I3.Extension
public import OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

abbrev ZFI3Axiom := OpenTuring.Theory.I3.Membership.withI3 OpenTuring.Theory.ZF.Axiom

abbrev ZFI3Provable := OpenTuring.Logic.Membership.Theory.Derives ZFI3Axiom

abbrev ZFI3Consistent := OpenTuring.Logic.Membership.Theory.Consistent ZFI3Axiom

def ZFI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  ZFI3Axiom.AssignmentValid E

end OpenTuring.Theory.I3
