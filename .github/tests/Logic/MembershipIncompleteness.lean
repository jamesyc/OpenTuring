module
import OpenTuring.Logic.Membership.SecondIncompleteness

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic

example (T : Membership.Theory) (B : DerivabilityData T.deduction)
    (consistent : T.Consistent) :
    ¬ T.Derives (.imp (B.box .bot) .bot) :=
  B.no_proof_of_internal_consistency consistent

example (T : Membership.Theory) (B : DerivabilityData T.closedDeduction)
    (consistent : T.Consistent) :
    ¬ T.closedDeduction.proves (T.closedDeduction.imp (B.box T.closedDeduction.falsum) T.closedDeduction.falsum) :=
  B.no_proof_of_internal_consistency consistent
