module
public import Berkeley_279.Proof.ArithmeticTheory
public import Berkeley_279.Proof.InternalSearch
public import Berkeley_279.Proof.SecondIncompleteness
@[expose] public section

namespace Berkeley_279.ArithmeticCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model
open OpenTuring.OmegaInterpretation.Total

/-- The certified theory transports internal refutations through the same
omega interpretation, proof compiler and literal machine implementation.
Only ordinary ZF consequences are needed to justify the interpretation. -/
theorem forces_of_liftZF
    (liftZF : ∀ {φ : Sentence ℒₛₑₜ}, (𝗭𝗙 : SetTheory) ⊢ φ → U ⊢ φ) :
    InternalRefutationForcesHalting T := by
  intro V _ _ proof
  let : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
  let : PAModel V := OpenTuring.Arithmetic.NativePA.model
  have setProof := OpenTuring.Calculus.CGB2.Certificates.Theory.refutation premises interp
    (interpFacts liftZF) (liftZF markAx_zf) proof
  exact Native.Model.actual_halts_of_compiles
    (OpenTuring.Calculus.CGB2.BeforeAX.Internal.refutation_words Source.extraAxiomsA
      (Source.resetA pam_models_PA) U native_axioms setProof)

end Berkeley_279.ArithmeticCalibration
