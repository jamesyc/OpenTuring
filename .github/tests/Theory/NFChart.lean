module
import OpenTuring.Theory.NF.FunctionChart

/-! A reusable chart construction does not import CS or a finite-cardinal
Infinity assertion. Its represented-injection prerequisite is explicit. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Cantorian.Sentence
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NF.FiniteCardinal
assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Theory.NF

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    (pair : V → V → V)
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    (defined : Definable E (fun _ : Fin 3 => 0) (fun args => pair (args 0) (args 1) = args 2)) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) :=
  model.extensionalChart_of_homogeneousPair pair injective defined

example {V : Type u} {E : V → V → Prop} (model : SetModel E)
    {universalSet graph marker : V} (universal : ∀ x, E x universalSet)
    (injection : Injection E universalSet universalSet graph)
    (omitted : ∀ x, ¬At E graph x marker) :
    ∃ app : V → V → V, Nonempty (ExtensionalChart E app) :=
  model.extensionalChart_of_universeInjection universal injection omitted

#print axioms OpenTuring.Theory.NF.SetModel.generated_exists
#print axioms OpenTuring.Theory.NF.SetModel.bijection_of_definable_injection
#print axioms OpenTuring.Theory.NF.SetModel.homogeneousPair_exists
#print axioms OpenTuring.Theory.NF.SetModel.extensionalChart_of_homogeneousPair
#print axioms OpenTuring.Theory.NF.SetModel.extensionalChart_of_universeInjection
