module
import OpenTuring.Arithmetic.Model.BasicLaws
import OpenTuring.Arithmetic.Model.Induction

set_option warningAsError true in
assert_not_imported OpenTuring.Arithmetic.Model.PA.Axioms OpenTuring.Arithmetic.Model.PA.Coding
  OpenTuring.Theory.ZF.Axioms

open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model

example {A : Type} [L_arith.Structure A] (laws : BasicLaws A) (x : A) :
    addA A x (zeroA A) = x := laws.add_zero x

example (family : InductionFamily) {A : Type} [L_arith.Structure A]
    (model : A ⊨ family.theory) : family.Holds A := family.holds_of_model model
