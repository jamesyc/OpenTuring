module
import OTAxiomCheck
import OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.FixedZF
assert_not_imported OpenTuring.Theory.ZF.Axioms

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Theory.NF
open OpenTuring.Theory.NF.ArithmeticInterpretation

example (h : withCS.Consistent) : FFL.Entailment.Consistent Cantorian.theory :=
  Cantorian.consistent h

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable Cantorian.theory (^⊥ : M)) :
    Bootstrapping.Provable FiniteAxioms.theory (^⊥ : M) :=
  Cantorian.internal_refutation_to_finite proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.source_consistent,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.consistent,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.extends_pa,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.absorb,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.absorb_neg,
  `OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian.internal_refutation_to_finite]
