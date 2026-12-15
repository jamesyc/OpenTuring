module
import Lean
import NFCS149.Calibration

/-! Exact kernel-axiom audit for the complete standard-natural native
calibration. Any additional axiom, including sorryAx, fails this module. -/
open Lean in
run_cmd do
  let groups : List (List Name × List Name) := [
    ([`propext, `Quot.sound], [
      `NFCS149.RegisterCompare.compare,
      `OpenTuring.Search.ProofCommands.plan_hit_append,
      `OpenTuring.Search.ProofCommands.plan_exhausts]),
    ([`propext, `Classical.choice, `Quot.sound], [
      `NFCS149.halts_iff_generated_two,
      `NFCS149.PhysicalStartup.halts_iff_epoch,
      `NFCS149.RegisterCommand.command_walk,
      `NFCS149.RegisterPlan.plan_walk,
      `NFCS149.RegisterPlan.plan_halts,
      `NFCS149.RegisterEpoch.native_halts_iff])]
  for (expected, declarations) in groups do
    for declaration in declarations do
      unless (← getEnv).contains declaration do
        throwError "Missing audited declaration {declaration}"
      let actual ← collectAxioms declaration
      unless actual.toList.all expected.contains && expected.all actual.contains do
        throwError "Unexpected assumptions for {declaration}: expected {expected}, got {actual}"
