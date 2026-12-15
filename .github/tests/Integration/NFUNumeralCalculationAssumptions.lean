module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.NumeralStock

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.functional,
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.addition,
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.multiplication,
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.lessThan,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.calculationSentence_proof,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_predicate,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_exists,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_functional,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_addition,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_multiplication,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.numeral_lessThan]

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Theory.NFU.Foundation
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

example (marker : Bootstrapping.Term M language) (n m : M) :
    PartitionNumerals.calculationTheory.internalize M ⊢
      NumeralPrinter.multiplicationFormula fixedNumeralInterpretation marker n m :=
  PartitionNumerals.numeral_multiplication PartitionNumerals.calculationTheory_proves marker n m

example (marker : Bootstrapping.Term M language) {n m : M} (less : n < m) :
    PartitionNumerals.calculationTheory.internalize M ⊢
      NumeralPrinter.lessThanFormula fixedNumeralInterpretation marker n m :=
  PartitionNumerals.numeral_lessThan PartitionNumerals.calculationTheory_proves marker less

example (p : M) : p ∈ Theory.Δ₁Class PartitionNumerals.calculationTheory ↔
    ∃ q ∈ PartitionNumerals.calculationSentences, p = (⌜q⌝ : M) :=
  OpenTuring.FirstOrder.FiniteTheoryCoding.mem_class_iff PartitionNumerals.calculationSentences p
