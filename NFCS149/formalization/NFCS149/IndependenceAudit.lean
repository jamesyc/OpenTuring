module
import Lean
import NFCS149.Independence

/-! Exact kernel-dependency audit for the constructed source bank and the
final machine theorems, including both independence directions. -/
open Lean in
run_cmd do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for root in [
      `OpenTuring.Theory.NFU.Foundation.FiniteBank.proves_bank,
      `NFCS149.sentence_of_finite_refutation,
      `NFCS149.sentence_of_companion_refutation,
      `NFCS149.halting_of_refutation,
      `NFCS149.nonhalting_iff_consistent,
      `NFCS149.halting_iff_refutable,
      `NFCS149.not_derives_nonhalting,
      `NFCS149.consistent_with_halting,
      `NFCS149.two_sided_independence,
      `NFCS149.consistent_extensions] do
    unless (← getEnv).contains root do
      throwError "Missing audited declaration {root}"
    let actual ← collectAxioms root
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {root}: {actual}"
