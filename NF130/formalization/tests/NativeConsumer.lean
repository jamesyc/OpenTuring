module
import Lean
import NF130.Machine
import NF130.Hardware
import NF130.Boot

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NF.CantorianSets

open NF130 OpenTuring.Machine

example : Halts ↔ ∃ n c, partialRun n = some c ∧ c.state = 44 ∧ c.head = false :=
  halts_iff_reaches

example : ¬ machine.HaltsIn 432108 Binary.Terminal.Config.init :=
  no_halt_through_boot (Nat.le_refl _)

example : hardware.CoreChecked machine.trans Binary.Terminal.Transition.go :=
  hardware_core_checked

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``terminal_iff, ``terminal_action, ``halts_iff_reaches, ``packed_agrees,
      ``native_boot, ``no_halt_through_boot, ``hardware_core_checked] do
    let actual ← collectAxioms name
    unless actual.toList.all allowed.contains do
      throwError "Unexpected assumptions for {name}: {actual}"
