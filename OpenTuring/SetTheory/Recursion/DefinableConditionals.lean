module
public import Foundation.FirstOrder.Tarski.Definability

/-! Definability of a total conditional function at any fixed arity. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion
open FFL FFL.FirstOrder

variable {L : Language} {V : Type*} [Tarski.Structure L V]

open Classical in
theorem conditional_defined {n : Nat} {condition : (Fin n → V) → Prop}
    {yes no : (Fin n → V) → V}
    (conditionDefined : Language.Definable L condition)
    (yesDefined : Language.DefinableFunction L yes)
    (noDefined : Language.DefinableFunction L no) :
    Language.DefinableFunction L (fun inputs => if condition inputs then yes inputs else no inputs) := by
  have lifted := conditionDefined.retraction Fin.succ
  apply ((lifted.and yesDefined).or (lifted.not.and noDefined)).of_iff
  intro inputs
  by_cases holds : condition (fun i => inputs i.succ) <;> simp only [holds,ite_true,ite_false,
    true_and,false_and,not_true_eq_false,not_false_eq_true,false_or,or_false]

end OpenTuring.SetTheory.Recursion
