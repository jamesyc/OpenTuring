module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.ClauseInstances

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.openFormula_induction,
  `OpenTuring.Arithmetic.Interpretation.closedGraph_at,
  `OpenTuring.Arithmetic.Interpretation.closedGraph_eval,
  `OpenTuring.Arithmetic.Interpretation.NumeralPrinter.Polynomial.calculate,
  `OpenTuring.FirstOrder.InternalGraphMembership.exists_graph_iff]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.proves_polynomial_coherence,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.proves_lessThan_membership,
  `OpenTuring.Theory.NFU.Foundation.FiniteClauseFacts.proves_clause,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.polynomial_membership,
  `OpenTuring.Theory.NFU.Foundation.PartitionNumerals.polynomial_below,
  `OpenTuring.Theory.NFU.Foundation.FiniteMatrixReading.matrix_reading,
  `OpenTuring.Theory.NFU.Foundation.FiniteReadingStock.sentence_proof,
  `OpenTuring.Theory.NFU.Foundation.ClauseDischarge.read_clause_with_inputs,
  `OpenTuring.Theory.NFU.Foundation.ClauseDischarge.read_clause]

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.Theory.NFU.Foundation
open OpenTuring.Arithmetic.Interpretation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

example (clause : OpenTuring.Theory.NF.FiniteAxioms.Clause) (numbers : Fin 4 → M)
    (marker truth cutoff : Bootstrapping.Term M language) {bound : M}
    (bounds : ∀ term ∈ OpenTuring.Theory.NF.FiniteAxioms.Numerical.support clause,
      term.val numbers Empty.elim < bound) :
    FiniteReadingStock.theory.internalize M ⊢
      NumeralPrinter.Polynomial.numeralAt fixedNumeralInterpretation marker bound cutoff 🡒
        ClauseDischarge.fixedFormula truth 🡒 ClauseDischarge.satFormula truth cutoff 🡒
          FiniteMatrixReading.numericMatrix marker truth
            (OpenTuring.Theory.NF.FiniteAxioms.Syntax.body clause) numbers :=
  ClauseDischarge.read_clause FiniteReadingStock.theory_proves clause numbers marker truth cutoff bounds

example (p : M) : p ∈ Theory.Δ₁Class FiniteReadingStock.theory ↔
    ∃ q ∈ FiniteReadingStock.sentences, p = (⌜q⌝ : M) :=
  OpenTuring.FirstOrder.FiniteTheoryCoding.mem_class_iff FiniteReadingStock.sentences p

example {sentence : Sentence language} (member : sentence ∈ FiniteReadingStock.sentences) :
    withInfinityCS ⊢ sentence := FiniteReadingStock.sentence_proof member
