module
import Lean
import NFCS149.ArithmeticCompanion

set_option warningAsError true
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open NFCS149.ArithmeticCompanion

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable theory (^⊥ : V)) :
    Bootstrapping.Provable OpenTuring.Theory.NF.FiniteAxioms.theory (^⊥ : V) :=
  internal_refutation_to_wk proof

example (proof : OpenTuring.Theory.NF.withCS.Derives
    (OpenTuring.Logic.Membership.Neg NFCS149.haltingSentence.formula)) : theory ⊢ ∼sentence :=
  absorbs_nonhalting proof

open Lean in
run_cmd do
  let expected := [`propext,`Classical.choice,`Quot.sound]
  for declaration in [
      `NFCS149.ArithmeticCompanion.consistent,
      `NFCS149.ArithmeticCompanion.extends_pa,
      `NFCS149.ArithmeticCompanion.absorbs_halting,
      `NFCS149.ArithmeticCompanion.absorbs_nonhalting,
      `NFCS149.ArithmeticCompanion.sentence_eval,
      `NFCS149.ArithmeticCompanion.internal_refutation_to_wk,
      `NFCS149.ArithmeticCompanion.sentence_of_core_refutation,
      `NFCS149.ArithmeticCompanion.sentence_of_readback_refutation] do
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: {actual}"
