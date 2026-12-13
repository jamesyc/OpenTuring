module
public import OpenTuring.Calculus.CGB2.Proof.Tait
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Logic
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model
open OpenTuring.Internal.Tait

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

/-- Internal Foundation refutations compile to a halting native proof word,
provided each internal axiom has its actual native translation compiled. -/
theorem refutation_words (E : AxiomPrefix (PAM V))
    (reset : Reset E)
    (U : Theory ℒₛₑₜ) [U.Δ₁]
    (axioms : ∀ p ∈ U.Δ₁Class (V := V), ∀ m,
      Compiles E (swA (PAM V) pam_models_PA (OpenTuring.Calculus.CGB2.Proof.Tait.encode (chiS m p))))
    (proof : Bootstrapping.Provable U (^⊥ : V)) :
    Compiles E (ofNatA (PAM V) 1) :=
  proofExtension_refutation E reset (OpenTuring.Calculus.CGB2.Proof.Tait.refutation (proofExtension E reset)
    (proofExtension_raw_defined E reset) U axioms proof)

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
