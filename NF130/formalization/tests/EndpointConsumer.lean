module
import Lean
import NF130

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.CantorianSets

open NF130
open FFL FFL.FirstOrder
open OpenTuring.Theory.NFU.Foundation

example : ∀ q : Option (Fin 130), GraphAccessible q := all_accessible

example : Halts ↔ Calculus.Generated 2 := halts_iff_generated_two

example : Halts → OpenTuring.Theory.NF.Provable .bot := refutation_of_halting

example : OpenTuring.Theory.NF.Consistent → ¬ Halts := nonhalting_of_consistent

example : (withInfinity theory ⊢ (⊥ : Sentence language)) → Halts :=
  halting_of_nfu_infinity_refutation

example (transfer : OpenTuring.Theory.NF.Provable .bot →
    withInfinity theory ⊢ (⊥ : Sentence language)) :
    Halts ↔ OpenTuring.Theory.NF.Provable .bot :=
  halts_iff_nf_refutation_of_transfer transfer

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``NF130.all_accessible, ``NF130.halts_iff_generated_two,
      ``NF130.refutation_of_halting, ``NF130.nonhalting_of_consistent,
      ``NF130.nfu_infinity_model_of_nonhalting, ``NF130.halting_of_nfu_infinity_refutation,
      ``NF130.halts_iff_nf_refutation_of_transfer] do
    let actual ← collectAxioms name
    unless actual.toList.all allowed.contains do
      throwError "Unexpected assumptions for {name}: {actual}"
