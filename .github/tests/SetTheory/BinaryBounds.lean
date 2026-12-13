module
import Turing.SetTheory.BinaryBounds

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Arithmetic.Model.PA.Axioms
  Turing.Arithmetic.Model.BinaryHistory.Bounded Turing.SetTheory.Arithmetic.OmegaPresentation

open Turing.Logic.Membership Turing.SetTheory.Arithmetic Turing.Machine.Binary.Terminal

example (n b : Nat) [NeZero n] : Closed (upperBound n b).formula :=
  (upperBound n b).bound

example {V : Type u} (E : V → V → Prop) (s : Nat → V) (M : TM 2)
    (h : eval E (upperBound 2 7).formula s) :
    eval E (machineBound M 7).formula s :=
  (reads_upperBound _ _ E s).mp h M
