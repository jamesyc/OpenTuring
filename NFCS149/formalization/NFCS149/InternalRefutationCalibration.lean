module
public import NFCS149.Interpretation.InternalNumericalRefutation
public import NFCS149.ModelCompleteness

/-! Internal finite applicative refutations imply the literal machine's
arithmetic halting sentence in the same PA model. The numerical refutation
reduction and the machine calibration are proved independently. -/
@[expose] public section
namespace NFCS149
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Calculus.Applicative
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem internal_halting_of_core_refutation (proof : Provable FirstOrder.coreTheory (^⊥ : V)) :
    PAM V ⊨ BinaryHistory.sigma1Halts machine :=
  internal_halting_of_generated_two (pam_models_PA (M := V))
    (Interpretation.InternalNumerical.model_generated_two_of_core_refutation proof)

theorem internal_halting_of_readback_refutation (proof : Provable FirstOrder.readbackTheory (^⊥ : V)) :
    PAM V ⊨ BinaryHistory.sigma1Halts machine :=
  internal_halting_of_generated_two (pam_models_PA (M := V))
    (Interpretation.InternalNumerical.model_generated_two_of_readback_refutation proof)

end NFCS149
