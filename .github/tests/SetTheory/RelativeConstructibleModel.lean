module
import OpenTuring.SetTheory.Classes.RelativeConstructibleModel

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Classes.Coded.Sequences OpenTuring.Theory.I0.UltrapowerSemantics

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

-- One carrier and one model construction serve both formula representations.
example (X : V) : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf X

example (X : V) : (basePoint X).val = X := rfl

example (X : V) {n : Nat} (φ : OpenTuring.FirstOrder.MembershipFragment.Formula n)
    (args : Fin n → ConstructiblePoint X) :
    (OpenTuring.FirstOrder.MembershipFragment.toFormula φ).Evalb args ↔ φ.eval (· ∈ ·) args :=
  OpenTuring.FirstOrder.MembershipFragment.toFormula_eval φ args

-- Generic class operations keep their individual theory requirements.
example {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] : (∅ : Subtype P).val = (∅ : V) :=
  TransitiveClass.empty_val

example {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭] (a : Subtype P) :
    (SetTheory.succ a).val = SetTheory.succ a.val := TransitiveClass.succ_val a
