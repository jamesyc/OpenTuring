module
import OpenTuring.Arithmetic.Model.Language


set_option warningAsError true in
assert_not_imported OpenTuring.Arithmetic.Model.Semantics OpenTuring.Arithmetic.Model.PA.Axioms
  OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic.Model

open OpenTuring.Arithmetic.Model
example : L_arith.BoundedFormula Empty 0 := eqFA (numTerm 2) (tAdd (tSucc tZero) tZero)
