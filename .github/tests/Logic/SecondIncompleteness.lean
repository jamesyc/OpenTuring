module
import OpenTuring.Logic.SecondIncompleteness


set_option warningAsError true in
assert_not_imported OpenTuring.Logic.Membership OpenTuring.Theory.ZF.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic

example {F : Type} {D : ImplicationalDeduction F} (B : DerivabilityData D)
    (consistent : ¬ D.proves D.falsum) :
    ¬ D.proves (D.imp (B.box D.falsum) D.falsum) :=
  B.no_proof_of_internal_consistency consistent
