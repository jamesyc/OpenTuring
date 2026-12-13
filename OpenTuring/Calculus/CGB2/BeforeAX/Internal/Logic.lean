module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler
public import OpenTuring.Calculus.CGB2.Proof.Logic
public import OpenTuring.Arithmetic.NativePA.Definability
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.FirstOrder
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model

section NamedArithmetic
variable {M : Type} [PAStructure M] [PAModel M]

/-- The finite-prefix proof-word compiler interprets the internal Hilbert
calculus in its unswapped code convention. -/
noncomputable def proofExtension (E : AxiomPrefix (PAM M))
    (reset : Reset E) : OpenTuring.Calculus.CGB2.Proof.Logic.Extension M where
  Prov p := Compiles E (swA (PAM M) pam_models_PA p)
  base := compiles_proof pam_models_PA reset
  mp first second := compiles_mp pam_models_PA reset
    (by simpa only [pa_swA_cIA pam_models_PA] using first) second
  gen x {_} previous := by
    simpa only [pa_swA_cQA pam_models_PA] using
      compiles_gen pam_models_PA reset (swA (PAM M) pam_models_PA x) previous

theorem proofExtension_defined (E : AxiomPrefix (PAM M))
    (reset : Reset E) :
    FiniteDefinable L_arith (PAM M) (fun args : Fin 1 → PAM M => (proofExtension E reset).Prov (args 0)) :=
  (compiles_defined pam_models_PA).comp (pa_definableFun1_swA pam_models_PA)

theorem proofExtension_refutation (E : AxiomPrefix (PAM M))
    (reset : Reset E)
    (proof : (proofExtension E reset).Prov (cFA (PAM M))) :
    Compiles E (ofNatA (PAM M) 1) := by
  have contradiction := (proofExtension E reset).mp
    ((proofExtension E reset).base (cProof_cExFalso (ofNatA (PAM M) 1))) proof
  simpa only [proofExtension, pa_swA_one pam_models_PA] using contradiction

end NamedArithmetic

section FoundationArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.NativePA
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

/-- The same predicate is first-order definable in Foundation arithmetic,
so its use in Foundation's nonstandard proof induction is justified. -/
theorem proofExtension_raw_defined (E : AxiomPrefix (PAM V))
    (reset : Reset E) :
    ℒₒᵣ-predicate (fun x : V => (proofExtension E reset).Prov ⟨x⟩) :=
  definable_raw (proofExtension_defined E reset)

end FoundationArithmetic
end OpenTuring.Calculus.CGB2.BeforeAX.Internal
