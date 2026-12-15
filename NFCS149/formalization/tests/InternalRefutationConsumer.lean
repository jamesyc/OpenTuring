module
import Lean
import NFCS149.InternalRefutationCalibration

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Theory.ZF.Axioms

open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

example (proof : Provable FirstOrder.readbackTheory (^⊥ : V)) :
    PAM V ⊨ BinaryHistory.sigma1Halts NFCS149.machine :=
  NFCS149.internal_halting_of_readback_refutation proof

open Lean in
run_cmd do
  let expected := [`propext,`Classical.choice,`Quot.sound]
  for declaration in [`NFCS149.internal_halting_of_core_refutation,
      `NFCS149.internal_halting_of_readback_refutation] do
    let actual ← collectAxioms declaration
    unless actual.toList.all expected.contains && expected.all actual.contains do
      throwError "Unexpected assumptions for {declaration}: {actual}"
