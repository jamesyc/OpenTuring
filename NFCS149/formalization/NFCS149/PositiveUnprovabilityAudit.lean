module
import Lean
import NFCS149.PositiveUnprovability

/-! Exact assumptions of the fixed sentence and its proved unprovability side. -/
open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `NFCS149.haltingSentence_in_nf,
    `NFCS149.not_derives_halting,
    `NFCS149.consistent_with_nonhalting]
  for declaration in declarations do
    unless (← getEnv).contains declaration do
      throwError "Missing audited declaration {declaration}"
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: expected {expected}, got {actual}"
