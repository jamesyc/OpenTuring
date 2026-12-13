module
import OpenTuring.SetTheory.BinaryBounds

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Arithmetic.Model.PA.Axioms
  OpenTuring.Arithmetic.Model.BinaryHistory.Bounded OpenTuring.SetTheory.Arithmetic.OmegaPresentation

open OpenTuring.Logic.Membership OpenTuring.SetTheory.Arithmetic OpenTuring.Machine.Binary.Terminal

example (n b : Nat) [NeZero n] : Closed (upperBound n b).formula :=
  (upperBound n b).bound

example {V : Type u} (E : V → V → Prop) (s : Nat → V) (M : TM 2)
    (h : eval E (upperBound 2 7).formula s) :
    eval E (machineBound M 7).formula s :=
  (reads_upperBound _ _ E s).mp h M
