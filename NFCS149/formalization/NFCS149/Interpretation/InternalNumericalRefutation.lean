module
public import NFCS149.Interpretation.InternalNumericalCore
public import NFCS149.Interpretation.InternalNumericalCantorian
public import OpenTuring.Calculus.Applicative.FirstOrder.FiniteReadback

/-! Internal refutations of the finite readback theory force a numerical
contradiction. The optional seventh machine row supplies exactly the additional
readback equations; the core reduction is separately reusable. -/
@[expose] public section
namespace NFCS149.Interpretation.InternalNumerical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem generated_two_of_readback_refutation (proof : Provable FirstOrder.readbackTheory (^⊥ : V)) :
    Generated (2 : V) := by
  by_contra no_contradiction
  exact (presentation (V := V)).readback_not_refutable rel_definable positive_congruence
    positive_laws (positive_proper no_contradiction) readback_laws proof

theorem model_generated_two_of_readback_refutation (proof : Provable FirstOrder.readbackTheory (^⊥ : V)) :
    ModelProofs.Generated (ofNatA (PAM V) 2) :=
  generated_two_iff.mpr (generated_two_of_readback_refutation proof)

end NFCS149.Interpretation.InternalNumerical
