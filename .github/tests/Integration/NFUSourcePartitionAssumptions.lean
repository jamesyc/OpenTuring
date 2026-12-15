module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Foundation.PartitionProofs
import OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
import OpenTuring.SetTheory.Classes.ConstructibleLadderSyntax

run_cmd OTAxiomCheck.check .subset OTAxiomCheck.standard [
  `OpenTuring.Theory.NFU.Foundation.GraphSyntax.graphFixed_defines,
  `OpenTuring.Theory.NFU.Foundation.rawRelation_defines,
  `OpenTuring.Theory.NFU.Foundation.fixedTemplates_wellDefined,
  `OpenTuring.Theory.NFU.Foundation.fixed_translate_eval,
  `OpenTuring.Theory.NFU.Foundation.PartitionSyntax.partition_value,
  `OpenTuring.Theory.NFU.Foundation.PartitionSyntax.proves_zero,
  `OpenTuring.Theory.NFU.Foundation.PartitionSyntax.proves_successor,
  `OpenTuring.Theory.NFU.Foundation.proves_fixed_zf,
  `OpenTuring.Theory.NFU.Foundation.proves_fixed_arithmetic,
  `OpenTuring.Theory.NFU.Foundation.fixedArithmetic_models_pa,
  `OpenTuring.Theory.NFU.Foundation.ArithmeticStock.currentStock_proof,
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.term_value,
  `OpenTuring.Theory.NF.FiniteAxioms.Numerical.atomTerm_value,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.sat_value,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.sat_number_value,
  `OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction.sat_value,
  `OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction.existsSat_value,
  `OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction.sat_number_value]

open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

example : withInfinityCS ⊢ PartitionSyntax.zeroSentence := PartitionSyntax.proves_zero
example : withInfinityCS ⊢ PartitionSyntax.successorSentence := PartitionSyntax.proves_successor
