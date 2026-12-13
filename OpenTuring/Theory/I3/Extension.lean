module
public import OpenTuring.Theory.I3.Sentence
public import OpenTuring.Logic.Membership.Extensions
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3.Membership

/-- Extend any axiom predicate in the membership language by the I₃ sentence. -/
def withI3 (base : OpenTuring.Logic.Membership.Theory) : OpenTuring.Logic.Membership.Theory :=
  OpenTuring.Logic.AxiomSet.adjoin base i3Axiom

end OpenTuring.Theory.I3.Membership
