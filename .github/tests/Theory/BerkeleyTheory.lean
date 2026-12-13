module
import OpenTuring.Theory.Berkeley.AxiomSemantics
import OpenTuring.Logic.Membership.SigmaReading
import OpenTuring.Theory.Berkeley.ZF

open OpenTuring.Logic.Membership

open OpenTuring.Logic.FirstOrder OpenTuring.Theory.Berkeley

example : berkeleyAxiom =
    (UncheckedSetFormula.someSet fun omega => UncheckedSetFormula.someSet fun delta => berkeleyAt omega delta) 0 := rfl

example : Closed berkeleyAxiom := berkeleyAxiom_closed

example {V : Type} (E : V → V → Prop) (env : Nat → V) :
    eval E berkeleyAxiom env ↔ ∃ omega delta, IsBerkeley E omega delta := eval_berkeleyAxiom

example (h : OpenTuring.Logic.FirstOrder.sigmaReading.Sound OpenTuring.Theory.Berkeley.zfBerkeley) :
    OpenTuring.Theory.Berkeley.zfBerkeley.Consistent := sigmaReading.consistent_of_soundness _ h
