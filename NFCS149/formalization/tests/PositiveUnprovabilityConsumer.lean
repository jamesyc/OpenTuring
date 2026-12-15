module
import NFCS149.PositiveUnprovability

set_option warningAsError true
assert_not_imported Challenge Solution OpenTuring.Theory.ZF.Axioms

example (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    ¬OpenTuring.Theory.NF.withCS.Derives NFCS149.haltingSentence.formula :=
  NFCS149.not_derives_halting sound

example (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
    OpenTuring.Logic.Membership.Theory.Consistent
      (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.NF.withCS
        (OpenTuring.Logic.Membership.Neg NFCS149.haltingSentence.formula)) :=
  NFCS149.consistent_with_nonhalting sound
