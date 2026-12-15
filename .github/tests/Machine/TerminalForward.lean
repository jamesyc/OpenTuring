module
import OpenTuring.Machine.Binary.Terminal.Forward

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open OpenTuring OpenTuring.Machine.Binary.Terminal

example {N : Nat} (machine : TM N) (first middle last : Config N) (a b : Nat)
    (before : PartialRun.advance (runningStep machine) first a = some middle)
    (after : PartialRun.advance (runningStep machine) middle b = some last) :
    machine.Reaches first last :=
  (reaches_of_advance machine before).trans (reaches_of_advance machine after)
