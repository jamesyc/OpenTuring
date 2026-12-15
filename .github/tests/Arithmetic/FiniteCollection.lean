module
import OTAxiomCheck
import OpenTuring.Arithmetic.FiniteCollection

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (source : V) {R : V → V → Prop} (defined : ℒₒᵣ-relation R)
    (total : ∀ x ∈ source, ∃ y, R x y) :
    ∃ bound, ∀ x ∈ source, ∃ y < bound, R x y :=
  OpenTuring.ArithmeticModel.finite_witness_bound defined source total

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.ArithmeticModel.interval_witness_bound,
  `OpenTuring.ArithmeticModel.finite_witness_bound]
