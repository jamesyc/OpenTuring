module
public import OpenTuring.Theory.I3.Extension
public import OpenTuring.Logic.Membership.TheorySemantics
public import OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

open OpenTuring.Logic.Membership (Formula choiceAxiom)

/-- The ZFC + I₃ preset is an ordinary composition of theory extensions. -/
def ZFCI3Axiom : Theory :=
  Membership.withI3 (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.ZF.Axiom choiceAxiom)

def ZFCI3Provable (p : Formula) : Prop :=
  OpenTuring.Logic.Membership.Theory.Derives ZFCI3Axiom p

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  OpenTuring.Logic.Membership.Theory.AssignmentValid ZFCI3Axiom E

end OpenTuring.Theory.I3
