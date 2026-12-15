module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalBooleanEvaluation.Soundness
import OpenTuring.FirstOrder.InternalBooleanEvaluation.Instances
import OpenTuring.FirstOrder.InternalTermEvaluation.Positivity

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.Calculus.Applicative.FirstOrder.Syntax
  OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalBooleanEvaluation
open OpenTuring.FirstOrder.InternalProof OpenTuring.FirstOrder.InternalPropositional

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] (key : AtomicKey L V)
    (stable : key.ShiftInvariant) (table sequent : V)
    (proof : DerivableBelow (∅ : Theory L) 0 sequent)
    (shape : QuantifierFreeSequent L sequent) :
    ∃ formula ∈ sequent, key.eval table formula = 1 :=
  key.sequent_sound stable table proof shape

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.eval_defined,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.support_defined,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.support_neg,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.mem_sequentSupport,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.grounded_shift,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.grounded_substitution,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.instance_eval,
  `OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey.cutFree_sound,
  `OpenTuring.FirstOrder.InternalTermEvaluation.Algebra.closed_positive]
