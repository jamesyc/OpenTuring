module
import Lean
import NF130.Interpretation.NFUModel

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.CantorianSets NF130.Machine

open NF130.Interpretation.Numerical

-- The literal transitivity row only handles positive ranks.
example {b c : Nat} (hc : 0 < c) (hb : Rel 0 b) (h : Rel 0 c) : Rel b c :=
  fork hc hb h

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``NF130.Interpretation.Numerical.fork,
      ``NF130.Interpretation.split_basis_of_not_generated,
      ``NF130.Interpretation.nfu_infinity_of_not_generated] do
    let actual ← collectAxioms name
    unless actual.toList.all allowed.contains do
      throwError "Unexpected assumptions for {name}: {actual}"
