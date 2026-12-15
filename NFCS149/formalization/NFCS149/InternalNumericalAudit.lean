module
import Lean
import NFCS149.Interpretation.InternalNumericalRefutation

/-! Exact kernel assumptions of the arbitrary-model numerical presentation
and its actual internal finite-theory refutation reductions. -/
open Lean in
run_cmd do
  let expected := [`propext,`Classical.choice,`Quot.sound]
  for declaration in [
      `NFCS149.Interpretation.InternalNumerical.ordinaryRows,
      `NFCS149.Interpretation.InternalNumerical.generated_definable,
      `NFCS149.Interpretation.InternalNumerical.rel_definable,
      `NFCS149.Interpretation.InternalNumerical.presentation,
      `NFCS149.Interpretation.InternalNumerical.positive_congruence,
      `NFCS149.Interpretation.InternalNumerical.positive_laws,
      `NFCS149.Interpretation.InternalNumerical.positive_proper,
      `NFCS149.Interpretation.InternalNumerical.cantorian_row,
      `NFCS149.Interpretation.InternalNumerical.readback_laws,
      `NFCS149.Interpretation.InternalNumerical.internal_term_positive,
      `NFCS149.Interpretation.InternalNumerical.model_generated_two_of_core_refutation,
      `NFCS149.Interpretation.InternalNumerical.model_generated_two_of_readback_refutation] do
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: {actual}"
