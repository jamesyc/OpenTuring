module
import OpenTuring.Theory.I3.FiniteSyntax

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Forcing.AmenableOrder

open OpenTuring.Logic.FirstOrder
open OpenTuring.SetTheory.Arithmetic (At)
open OpenTuring.Theory.I3

universe u

def fifthVariableFormula : LocalFormula 5 :=
  .bind 4 (.conj (.member 4 0) (.neg (.equal 4 1)))

example {V : Type u} {E : V → V → Prop} (model : ZFModel E)
    {w height stage graph : V} (witness : Witness E w height stage graph)
    (s t : Fin 5 → V) (inside : ∀ i, E (s i) stage)
    (mapped : ∀ i, At E graph (s i) (t i)) :
    fifthVariableFormula.eval E (fun x => E x stage) s ↔
      fifthVariableFormula.eval E (fun x => E x stage) t :=
  witness.preserves_finite_formula model fifthVariableFormula s t inside mapped
