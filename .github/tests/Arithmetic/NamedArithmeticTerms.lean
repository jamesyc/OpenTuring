module
import OpenTuring.ClassicalProof.Arithmetic.Terms

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models OpenTuring.RegisterMachine.ModelArithmetic
  Mathlib.Data.Nat.Notation

open OpenTuring.ClassicalProof

example : (PATerm.add (.var 0) (.var 1)).subst 0 (.succ .zero) =
    .add (.succ .zero) (.var 1) := rfl

example (rename : Nat → Nat) :
    (PAFormula.all 3 (.eq (.var 3) (.var 7))).rename rename =
      .all (rename 3) (.eq (.var (rename 3)) (.var (rename 7))) := rfl
