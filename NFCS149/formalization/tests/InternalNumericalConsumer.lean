module
import NFCS149.InternalNumericalAudit
import NFCS149.Interpretation.InternalNumericalRefutation

set_option warningAsError true
assert_not_imported NFCS149.Machine NFCS149.Calibration NFCS149.ModelCompleteness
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

example (proof : Provable FirstOrder.readbackTheory (^⊥ : V)) :
    NFCS149.ModelProofs.Generated (ofNatA (PAM V) 2) := model_generated_two_of_readback_refutation proof

example (term : Bootstrapping.Term V FirstOrder.language) :
    0 < (presentation (V := V)).algebra.eval FirstOrder.language 0 1 term.val := internal_term_positive term
