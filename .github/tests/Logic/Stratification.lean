module
import OpenTuring.Logic.StratificationCertificate

set_option warningAsError true

assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.Semantics
assert_not_imported OpenTuring.Theory.NFU.Semantics OpenTuring.Theory.NF.CantorianSets
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF

private def witness : TypeAnnotatedFormula := .all (-1) (.mem 0 1)

example : witness.check [0] = true := rfl
example : witness.check [1] = false := rfl
example : witness.check [] = false := rfl

example : Bound (.all (.mem 0 1)) 1 ∧ StratifiedAt (TypeAnnotatedFormula.types [0]) (.all (.mem 0 1)) :=
  witness.sound [0] rfl

example : ¬ Stratified (.mem 0 0) := not_stratified_self_mem 0

#print axioms OpenTuring.Theory.NF.StratifiedAt.rename
#print axioms OpenTuring.Theory.NF.TypeAnnotatedFormula.sound
#print axioms OpenTuring.Theory.NF.TypeAnnotatedFormula.complete
