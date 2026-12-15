module
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.Logic.SatisfactionSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder

def ZFCModel {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ p, OpenTuring.Theory.ZF.Axiom p ∨ p = choiceAxiom → ∀ env, eval E p env

namespace ZFCModel

variable {V : Type u} {E : V → V → Prop}

variable (h : ZFCModel E)
include h

theorem zf : ZFModel E := fun p hp => h p (.inl hp)

theorem choice (env : Nat → V) (family : V) (nonempty : ∀ a, E a family → ∃ x, E x a) :
    ∃ f, OpenTuring.SetTheory.Arithmetic.FunctionOn E f family ∧
      ∀ x y, E x family → OpenTuring.SetTheory.Arithmetic.At E f x y → E y x := by
  have ax := h choiceAxiom (Or.inr rfl) env
  have own := (eval_congr_bound choiceAxiom choice_closed
    (t := UncheckedSetFormula.assignment 0 env (env 0)) (fun i hi => by omega)).mp ax
  let p := UncheckedSetFormula.every fun family =>
    UncheckedSetFormula.implies (UncheckedSetFormula.eachIn family fun x =>
      UncheckedSetFormula.someIn x fun y => UncheckedSetFormula.eq y y)
      (UncheckedSetFormula.someSet fun f => UncheckedSetFormula.both (UncheckedSetFormula.functionOn f family)
        (UncheckedSetFormula.eachIn family fun x => UncheckedSetFormula.every fun y =>
          UncheckedSetFormula.implies (UncheckedSetFormula.graphValue f x y) (UncheckedSetFormula.mem y x)))
  change UncheckedSetFormula.holds E p 0 env (env 0) at own
  simp (disch := omega) only [p, UncheckedSetFormula.holds_every, UncheckedSetFormula.holds_implies, UncheckedSetFormula.holds_eachIn,
    UncheckedSetFormula.holds_someIn, UncheckedSetFormula.holds_eq, UncheckedSetFormula.holds_someSet, UncheckedSetFormula.holds_both,
    UncheckedSetFormula.holds_functionOn, UncheckedSetFormula.holds_graphValue, UncheckedSetFormula.holds_mem, OpenTuring.Store.get_set,
    OpenTuring.Store.get_set_other, and_true] at own
  obtain ⟨f, hf, value⟩ := own family nonempty
  exact ⟨f,hf,fun x y hx hy => value x hx y hy⟩

end ZFCModel
end OpenTuring.Logic.FirstOrder
