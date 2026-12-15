module
import OTAxiomCheck
import OpenTuring.Logic.RefutationForcing

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms OpenTuring.RegisterMachine.Basic

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

example (T : ArithmeticTheory) [T.Δ₁] [𝗣𝗔 ⪯ T] [Consistent T]
    (event : ArithmeticSentence)
    (forced : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Bootstrapping.Provable T (^⊥ : M) → M↓[ℒₒᵣ] ⊧ event) : ¬T ⊢ ∼event :=
  OpenTuring.Logic.negative_unprovable_of_refutation_forcing T event forced

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Logic.consistency_of_negative_forcing,
  `OpenTuring.Logic.negative_unprovable_of_refutation_forcing]
