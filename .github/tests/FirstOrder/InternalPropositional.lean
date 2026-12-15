module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalPropositional.Proofs

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalProof OpenTuring.FirstOrder.InternalPropositional

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
    (assignment : AtomAssignment S T V) (stable : assignment.ShiftInvariant)
    (U : Theory T) [U.Δ₁] {s : V} (proof : DerivableBelow (∅ : Theory S) 0 s)
    (shape : QuantifierFreeSequent S s) : Derivable U (assignment.sequent s) :=
  (assignment.transport_sequent stable U proof shape).derivable

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalPropositional.cutFree_qf_induction,
  `OpenTuring.FirstOrder.InternalPropositional.AtomAssignment.formula_formed,
  `OpenTuring.FirstOrder.InternalPropositional.AtomAssignment.formula_neg,
  `OpenTuring.FirstOrder.InternalPropositional.AtomAssignment.formula_shift,
  `OpenTuring.FirstOrder.InternalPropositional.AtomAssignment.transport,
  `OpenTuring.FirstOrder.InternalPropositional.AtomAssignment.transport_sequent]
