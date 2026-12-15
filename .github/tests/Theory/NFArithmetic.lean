module
import OpenTuring.Theory.NF.Arithmetic

/-! Homogeneous graph recursion and arithmetic laws have no Infinity, CS,
ZF, or arithmetic-backend dependency. A Peano domain is explicit here. -/
set_option warningAsError true

assert_not_imported OpenTuring.Theory.NF.Infinity OpenTuring.Theory.NF.Naturals
assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.Theory.NF.CantorianSets
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic
assert_not_imported Mathlib.Logic.Function.Basic

open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (natural : NaturalSystem E) :
    OpenTuring.Arithmetic.OperationLaws natural.zeroElement natural.succElement
      (natural.addElement model) (natural.mulElement model) := natural.operationLaws model

example {V : Type u} {E : V → V → Prop} (model : SetModel E) (natural : NaturalSystem E) :
    Definable E (fun _ : Fin 3 => 0)
      (fun args => natural.mul model (args 0) (args 1) = args 2) := natural.mul_defined model

#print axioms OpenTuring.Theory.NF.NaturalSystem.recurse_defined
#print axioms OpenTuring.Theory.NF.NaturalSystem.operationLaws
