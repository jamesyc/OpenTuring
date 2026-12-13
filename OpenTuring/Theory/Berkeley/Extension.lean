module
public import OpenTuring.Theory.Berkeley.Sentence
public import OpenTuring.Logic.Membership.Extensions
public import OpenTuring.Logic.Membership.TheorySemantics
@[expose] public section

namespace OpenTuring.Theory.Berkeley.Membership

/-- Add the Berkeley sentence to an arbitrary membership theory. The chosen
base determines all additional axioms, including any choice principle. -/
def withBerkeley (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Logic.AxiomSet.adjoin base berkeleyAxiom

end OpenTuring.Theory.Berkeley.Membership
