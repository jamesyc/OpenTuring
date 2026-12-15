module
import NFCS149.Nonhalting

set_option warningAsError true
assert_not_imported Challenge Solution OpenTuring.Theory.ZF.Axioms

example (consistent : OpenTuring.Logic.Membership.Theory.Consistent OpenTuring.Theory.NF.withCS) :
    ¬NFCS149.machine.Halts := NFCS149.nonhalting_of_consistent consistent

example (halted : NFCS149.machine.Halts) :
    OpenTuring.Logic.Membership.Theory.Derives OpenTuring.Theory.NF.withCS .bot :=
  NFCS149.refutation_of_halting halted
