module
import Lean
import NFCS149.Nonhalting

/-! Exact assumptions of the external NF+CS-to-nonhalting implication. -/
open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for declaration in [`NFCS149.nonhalting_of_consistent, `NFCS149.refutation_of_halting] do
    unless (← getEnv).contains declaration do
      throwError "Missing audited declaration {declaration}"
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: expected {expected}, got {actual}"
