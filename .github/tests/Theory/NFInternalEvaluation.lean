module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtomTruthSets
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalSampleTables
import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluationWindows

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.SetTheory.Cantorian.Basic
  OpenTuring.SetTheory.Supported.Tower OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalCodes.symbol_finite,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalCodes.first_binary,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation.eval_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation.eval_mem,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation.eval_binary,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation.eval_binary_in_window,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truth_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truth_member,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truth_equal,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truth_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truthSet_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truthSet_local,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truthColorGraph_function,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms.truthColorGraph_value,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.table_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.table_entry,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.named_index_of_admitted_eq,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.named_index_of_admitted_agreement,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.index_bounded,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.sampleTable_defined,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.sampleTableGraph_isFunction,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.sampleTableGraph_entry,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.named_index_of_bound_agreement,
  `OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices.tables_agree_of_outer_homogeneous]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.SetTheory.Recursion
open OpenTuring.Theory.NF.FiniteAxioms.Evaluation
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Atom zero is a valid membership code with both term codes zero. The
semantic boundary case uses the actual evaluator's defaults at k and k+1. -/
example (localAlgebra : LocalEvaluation.LocalAlgebra V) (membership : V → V → V → V → Prop)
    (placement position : V) :
    InternalAtoms.truth localAlgebra membership placement (0 : arithmeticTranslation.Model V).val position ↔
      position ∈ lh placement ∧ NaturalOffsets.shift 1 position ∈ lh placement ∧
        membership (znth placement position) (znth placement (NaturalOffsets.shift 1 position))
          (localAlgebra.default (znth placement position))
          (localAlgebra.default (znth placement (NaturalOffsets.shift 1 position))) := by
  have reading := InternalAtoms.truth_member localAlgebra membership placement position
    (0 : arithmeticTranslation.Model V) 0
  simp only [Tags.evenCode,OpenTuring.Encoding.Pairing.Square.pair,add_zero,mul_zero] at reading
  rw [reading]
  constructor
  · rintro ⟨inside,next,holds⟩
    rw [InternalEvaluation.eval_null localAlgebra placement 0 inside Codes.not_recognized_zero,
      InternalEvaluation.eval_null localAlgebra placement 0 next Codes.not_recognized_zero] at holds
    exact ⟨inside,next,holds⟩
  · rintro ⟨inside,next,holds⟩
    refine ⟨inside,next,?_⟩
    rw [InternalEvaluation.eval_null localAlgebra placement 0 inside Codes.not_recognized_zero,
      InternalEvaluation.eval_null localAlgebra placement 0 next Codes.not_recognized_zero]
    exact holds
