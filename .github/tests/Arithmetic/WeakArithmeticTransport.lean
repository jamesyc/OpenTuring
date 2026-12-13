module
import OpenTuring.ClassicalProof.Arithmetic.Transport

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models
  OpenTuring.Arithmetic.Model.PA.Axioms OpenTuring.Theory.ZF.Axioms

open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
universe u

example {M : Type u} [PAStructure M] [ArithmeticLaws M] (a : PAM M) :
    PAM.succ a = a + 1 := PAM.succ_eq_add_one a

example {M : Type u} [PAStructure M] [ArithmeticLaws M] (a : PAM M) :
    a * 0 = 0 := PAM.pam_mul_zero a

example {M : Type u} [PAStructure M] (admitted : PAFormula → Prop)
    [FormulaInduction M admitted] : FormulaInduction (PAM M) admitted := inferInstance

example {M : Type u} [PAStructure M] (a b : PAM M) : a ≤ a + b :=
  PAM.le_add_right_pam a b

example {M : Type u} [PAStructure M] [ArithmeticLaws M] (a : PAM M) :
    a + 1 ≠ 0 := PAM.add_one_ne_zero a

example {M : Type u} [PAStructure M] [ArithmeticLaws M] (a : PAM M) :
    a < a + 1 := PAM.lt_succ_self_pam a
