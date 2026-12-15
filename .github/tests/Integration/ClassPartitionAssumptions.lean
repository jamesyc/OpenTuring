module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Partition

run_cmd OTAxiomCheck.check .exact [`propext, `Classical.choice] [
  `OpenTuring.SquareRepresentation.SquareContext.partition_zero]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SquareRepresentation.SquareContext.ordinalSample_succ,
  `OpenTuring.SquareRepresentation.SquareContext.greedyOrdinal_unbounded,
  `OpenTuring.SquareRepresentation.SquareContext.partition_succ,
  `OpenTuring.Theory.NFU.SetModel.fixed_classComprehension,
  `OpenTuring.Theory.NFU.SetModel.fixed_coherentRecurrence,
  `OpenTuring.Theory.NFU.SetModel.fixed_partition_succ,
  `OpenTuring.Theory.NFU.SetModel.fixed_partition_numeral]
