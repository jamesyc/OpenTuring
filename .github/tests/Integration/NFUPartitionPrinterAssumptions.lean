module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.PartitionPrinter

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.predicate,
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.exists_value,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.printerSentence_proof,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.internal_partition,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.internal_partition_code,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.internal_numeral_exists]

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Theory.NFU.Foundation
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

example (marker : Bootstrapping.Term M language) (n : M) :
    PartitionNumerals.printerTheory.internalize M ⊢
      NumeralPrinter.predicateFormula fixedNumeralInterpretation
        PartitionNumerals.predicateDef marker n :=
  PartitionNumerals.internal_partition marker n

example (marker : Bootstrapping.Term M language) (n : M) :
    IsSemiformula language 1 (NumeralPrinter.valueCode fixedNumeralInterpretation marker.val n) :=
  NumeralPrinter.valueCode_semiformula fixedNumeralInterpretation marker.val n marker.isSemiterm

example (p : M) : p ∈ Theory.Δ₁Class PartitionNumerals.printerTheory ↔
    ∃ q ∈ PartitionNumerals.printerSentences, p = (⌜q⌝ : M) :=
  OpenTuring.FirstOrder.FiniteTheoryCoding.mem_class_iff PartitionNumerals.printerSentences p
