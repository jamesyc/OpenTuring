module
public import Berkeley_279.Proof.ArithmeticTheory
public import Berkeley_279.Proof.SecondIncompleteness
public import Berkeley_279.Interpretation.NamedBerkeley
public import OpenTuring.Calculus.CGB2.Named.Consequence
public import OpenTuring.Calculus.CGB2.Certificates.Standard
public import OpenTuring.Calculus.CGB2.Named.Tait.Quotation
public import OpenTuring.Calculus.CGB2.Named.Tait.Semantics

open OpenTuring.Logic.Membership (ND)
@[expose] public section

namespace Berkeley_279.ArithmeticCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Internal OpenTuring.Internal.Tait OpenTuring.Halting
open OpenTuring.ClassicalProof.Named

/-- Semantic consequence produces an ordinary finite Hilbert proof under
the same four closed literal premises used by the internal compiler. -/
theorem native_of_valid (θ : Sentence ℒₛₑₜ)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      Theory.Model (fun x y : V => x ∈ y) → V↓[ℒₛₑₜ] ⊧ θ) :
    CGB2Proof (premises.foldr cI (CGB2Recode.recode (chiS 0 (⌜θ⌝ : Nat)))) := by
  have proof : ND NamedTheory.Axiom [] (OpenTuring.Calculus.CGB2.Named.Tait.named θ) := by
    apply OpenTuring.Calculus.CGB2.Named.Debruijn.named_complete (OpenTuring.Calculus.CGB2.Named.Tait.named_closed θ)
    intro V mem inhabited model env
    let : Nonempty V := inhabited
    let : SetStructure V := ⟨fun y x => mem x y⟩
    have namedModel : NamedTheory.Model (fun x y : V => x ∈ y) := model
    let : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := Interpretation.canonical_model_is_ZF namedModel.native
    exact (OpenTuring.Calculus.CGB2.Named.Tait.named_meaning (fun _ _ => FFL.FirstOrder.SetTheory.mem_ext) θ env).mpr
      (valid V namedModel.berkeley)
  exact OpenTuring.Calculus.CGB2.Named.ClosedContext.discharge
    (.mp (NamedTheory.context_of_proof proof) (.thm (OpenTuring.Calculus.CGB2.Named.Tait.compilation_sentence θ).2))

/-- The certified set theory contains every consequence of the intended
ZF plus Berkeley theory, without assuming a model exists. -/
theorem set_consequence (θ : Sentence ℒₛₑₜ)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      Theory.Model (fun x y : V => x ∈ y) → V↓[ℒₛₑₜ] ⊧ θ) : U ⊢ θ :=
  OpenTuring.Calculus.CGB2.Certificates.Theory.proves_of_native ℒₛₑₜ premises OpenTuring.Arithmetic.CodeFunction.identity θ (native_of_valid θ valid)

theorem liftZF {θ : Sentence ℒₛₑₜ} (proof : (𝗭𝗙 : SetTheory) ⊢ θ) : U ⊢ θ :=
  set_consequence θ (fun V _ _ _ _ => models_of_provable
    (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) proof)

/-- Arithmetic consequences are read in the same model's omega and admitted
by the same finite native certificate, using the total interpretation. -/
theorem absorb : AbsorbsOmegaConsequences T := by
  intro σ valid
  apply OpenTuring.Calculus.CGB2.Certificates.Theory.proves_of_native ℒₒᵣ premises
    (OpenTuring.Arithmetic.Interpretation.codeFunction OpenTuring.OmegaInterpretation.Total.interp) σ
  change CGB2Proof (premises.foldr cI (CGB2Recode.recode
    (chiS 0 (OpenTuring.Arithmetic.Interpretation.kax OpenTuring.OmegaInterpretation.Total.interp (⌜σ⌝ : Nat)))))
  rw [← OpenTuring.OmegaInterpretation.Total.quote_kaxS σ]
  exact native_of_valid _ (fun V _ _ _ model =>
    (OpenTuring.OmegaInterpretation.Total.kaxS_iff σ).mpr (valid V model))

end Berkeley_279.ArithmeticCalibration
