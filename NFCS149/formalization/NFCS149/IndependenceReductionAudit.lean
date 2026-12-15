module
import Lean
import NFCS149.IndependenceReduction

/-! The audit checks kernel dependencies, separately from the explicit
finite-bank proof argument in each theorem's type. -/

open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for root in [
      `NFCS149.IndependenceReduction.sentence_of_finite_refutation,
      `NFCS149.IndependenceReduction.sentence_of_companion_refutation,
      `NFCS149.IndependenceReduction.halting_of_refutation_of_bank,
      `NFCS149.IndependenceReduction.nonhalting_iff_consistent_of_bank,
      `NFCS149.IndependenceReduction.halting_iff_refutable_of_bank,
      `NFCS149.IndependenceReduction.not_derives_nonhalting_of_bank,
      `NFCS149.IndependenceReduction.consistent_with_halting_of_bank,
      `NFCS149.IndependenceReduction.two_sided_independence_of_bank,
      `NFCS149.IndependenceReduction.consistent_extensions_of_bank] do
    unless (← getEnv).contains root do
      throwError "Missing audited declaration {root}"
    let actual ← collectAxioms root
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {root}: {actual}"
