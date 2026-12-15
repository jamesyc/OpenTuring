module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalProof.FiniteElimination

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.Theory.ZF.Axioms
  OpenTuring.Calculus.Applicative.FirstOrder.Syntax OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalProof.finite_eliminate,
  `OpenTuring.FirstOrder.InternalProof.conditional_eliminate]
