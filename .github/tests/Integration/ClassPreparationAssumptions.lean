module
import OTAxiomCheck
import OpenTuring.Theory.NFU.Preparation

run_cmd OTAxiomCheck.check .exact [`propext, `Quot.sound] [
  `OpenTuring.SquareRepresentation.SquareContext.OrderTypeWitness.wellOrder]
run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SquareRepresentation.SquareContext.leastClassValue_exists,
  `OpenTuring.SquareRepresentation.SquareContext.hostedSamples_common_bound,
  `OpenTuring.SquareRepresentation.SquareContext.preparation_two_stages,
  `OpenTuring.SquareRepresentation.SquareContext.preparation,
  `OpenTuring.SetTheory.Classes.TransitiveClass.collapse_val,
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_classWellOrder,
  `OpenTuring.SquareRepresentation.SquareContext.constructible_preparation_host,
  `OpenTuring.SquareRepresentation.SquareContext.constructible_preparation,
  `OpenTuring.Theory.NFU.SetModel.fixed_constructible_samples_common_bound,
  `OpenTuring.Theory.NFU.SetModel.fixed_constructible_preparation]
