module
import Lean
import NFCS149.Interpretation.InternalNumericalCore

set_option warningAsError true
assert_not_imported NFCS149.Interpretation.InternalNumericalCantorian NFCS149.Machine
  OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax OpenTuring.Theory.ZF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
open NFCS149.Interpretation.InternalNumerical
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

example (proof : Provable FirstOrder.coreTheory (^⊥ : V)) :
    NFCS149.ModelProofs.Generated (ofNatA (PAM V) 2) := model_generated_two_of_core_refutation proof

open Lean in
run_cmd do
  let expected := [`propext,`Classical.choice,`Quot.sound]
  for declaration in [
      `NFCS149.Interpretation.InternalNumerical.ordinaryRows,
      `NFCS149.Interpretation.InternalNumerical.presentation,
      `NFCS149.Interpretation.InternalNumerical.positive_congruence,
      `NFCS149.Interpretation.InternalNumerical.positive_laws,
      `NFCS149.Interpretation.InternalNumerical.positive_proper,
      `NFCS149.Interpretation.InternalNumerical.model_generated_two_of_core_refutation] do
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: {actual}"
