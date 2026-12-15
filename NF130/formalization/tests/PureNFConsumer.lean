module
import Lean
import NF130.Interpretation.NFModel

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.CantorianSets NF130.Machine

open NF130

example (consistent : OpenTuring.Theory.NF.Consistent) : ¬ Calculus.Generated 2 :=
  Interpretation.generated_ne_two_of_consistent consistent

example (proof : Calculus.Generated 2) : OpenTuring.Theory.NF.Provable .bot :=
  Interpretation.refutation_of_generated_two proof

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``NF130.Interpretation.generated_ne_two_of_consistent,
      ``NF130.Interpretation.refutation_of_generated_two] do
    let actual ← collectAxioms name
    unless actual.toList.all allowed.contains do
      throwError "Unexpected assumptions for {name}: {actual}"
