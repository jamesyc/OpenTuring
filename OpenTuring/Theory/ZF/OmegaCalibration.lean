module
public import OpenTuring.Logic.Refutation
public import OpenTuring.SetTheory.Omega.FoundationCoherence
public import OpenTuring.Theory.ZF.ArithmeticSentences
public import OpenTuring.Theory.ZF.FoundationModels

open OpenTuring.Logic.Membership

/-! Transfer arithmetic consistency through the internal naturals of models
of a membership theory extending ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.OmegaCalibration

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.OmegaInterpretation
open OpenTuring.Logic.Membership

/-- Arithmetic consequences common to the internal naturals of the source
models are provable in the calibrated arithmetic theory. -/
def Absorbs (axioms : Formula → Prop) (T : ArithmeticTheory) : Prop :=
  ∀ σ : ArithmeticSentence,
    (∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      (∀ p, axioms p → ∀ s : Nat → V, eval (· ∈ ·) p s) →
        (arithmeticTranslation.Model V)↓[ℒₒᵣ] ⊧ σ) →
    T ⊢ σ

/-- The chosen event follows from an internal refutation in each model of PA. -/
def RefutationForces (T : ArithmeticTheory) [T.Δ₁] (event : ArithmeticSentence) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
    Bootstrapping.Provable T (^⊥ : M) → event.Evalb (![] : Fin 0 → M)

theorem extends_pa {axioms : Formula → Prop} {T : ArithmeticTheory}
    (absorb : Absorbs axioms T) : 𝗣𝗔 ⪯ T :=
  weakerThan_iff.mpr fun proof =>
    absorb _ (fun V _ _ _ _ => models_of_provable
      (omega_models_peano (V := V)) proof)

theorem extends_sigma1 {axioms : Formula → Prop} {T : ArithmeticTheory}
    (absorb : Absorbs axioms T) : 𝗜𝚺₁ ⪯ T :=
  Entailment.WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) (extends_pa absorb)

theorem consistent_of_absent {T : ArithmeticTheory} [T.Δ₁] {event : ArithmeticSentence}
    (forces : RefutationForces T event) (absent : ¬event.Evalb (![] : Fin 0 → Nat)) :
    FFL.Entailment.Consistent T := by
  apply FFL.Entailment.consistent_iff_unprovable_bot.mpr
  intro proof
  have internal : Bootstrapping.Provable T (^⊥ : Nat) := by
    simpa only [Sentence.quote_falsum] using Bootstrapping.internalize_provability (V := Nat) proof
  exact absent (forces Nat internal)

theorem consistency_of_negative_proof {axioms : Formula → Prop} {T : ArithmeticTheory} [T.Δ₁]
    {claim : Formula} {event : ArithmeticSentence}
    (includesZF : ∀ p, OpenTuring.Theory.ZF.Axiom p → axioms p)
    (reading : ReadsOnOmega claim event) (absorb : Absorbs axioms T)
    (forces : RefutationForces T event) (proof : Theory.Derives axioms (Neg claim)) :
    T ⊢ T.standardProvability.con := by
  apply absorb
  intro V _ _ _ model
  let E : V → V → Prop := (· ∈ ·)
  let env : Nat → V := fun _ => ∅
  have zf : OpenTuring.Theory.ZF.Model E := fun p hp => model p (includesZF p hp)
  have negative : ¬eval E claim env := by
    obtain ⟨Γ, fromAxioms, derivation⟩ := proof
    exact sound E derivation env (fun q hq => model q (fromAxioms q hq) env)
  have absent : ¬event.Evalb (![] : Fin 0 → arithmeticTranslation.Model V) := by
    intro history
    exact negative ((reading.reads V E inferInstance zf env (foundationOmega zf)).mpr
      ((foundationOmega_eval zf _).mpr (by simpa only [models_iff] using history)))
  simpa only [models_iff] using
    OpenTuring.Logic.models_consistency_of_refutation_implies
      (M := arithmeticTranslation.Model V) T (forces _) absent

theorem neg_unprovable {axioms : Formula → Prop} {T : ArithmeticTheory} [T.Δ₁]
    {claim : Formula} {event : ArithmeticSentence}
    (includesZF : ∀ p, OpenTuring.Theory.ZF.Axiom p → axioms p)
    (reading : ReadsOnOmega claim event) (absorb : Absorbs axioms T)
    (forces : RefutationForces T event) (absent : ¬event.Evalb (![] : Fin 0 → Nat)) :
    ¬Theory.Derives axioms (Neg claim) := by
  letI : 𝗜𝚺₁ ⪯ T := extends_sigma1 absorb
  letI : FFL.Entailment.Consistent T := consistent_of_absent forces absent
  exact OpenTuring.Logic.unprovable_of_consistency_transfer T
    (consistency_of_negative_proof includesZF reading absorb forces)

end OpenTuring.Theory.ZF.OmegaCalibration
