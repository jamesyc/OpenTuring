module
public import NFCS149.Interpretation.InternalNumericalAlgebra
public import OpenTuring.Calculus.Applicative.FirstOrder.FiniteCore

/-! Internal core refutations produce actual numerical derivations. The
finite satisfaction argument uses the six ordinary row algebra and genuine
PA-internal Herbrand extraction, splitting and truth-table evaluation. -/
@[expose] public section
namespace NFCS149.Interpretation.InternalNumerical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.Applicative
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem generated_two_of_core_refutation (proof : Provable FirstOrder.coreTheory (^⊥ : V)) :
    Generated (2 : V) := by
  by_contra no_contradiction
  exact (presentation (V := V)).core_not_refutable rel_definable positive_congruence
    positive_laws (positive_proper no_contradiction) proof

theorem model_generated_two_of_core_refutation (proof : Provable FirstOrder.coreTheory (^⊥ : V)) :
    ModelProofs.Generated (ofNatA (PAM V) 2) :=
  generated_two_iff.mpr (generated_two_of_core_refutation proof)

end NFCS149.Interpretation.InternalNumerical
