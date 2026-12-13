module
public import OpenTuring.Arithmetic.Interpretation.StandardAxioms
public import OpenTuring.Arithmetic.Interpretation.CodeFunction
public import OpenTuring.Arithmetic.Presentation.Certified
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! The effective arithmetic companion of a theory equipped with an interpretation
of arithmetic. A certificate is a proof of the translated arithmetic sentence. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.Companion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {Target : Language} [Target.Encodable] [Target.LORDefinable] (ι : Interp Target)

theorem translation_closed (φ : ArithmeticSentence) :
    shift Target (⌜kaxP ι φ⌝ : Nat) = ⌜kaxP ι φ⌝ := by
  rw [quote_kaxP]
  exact kax_shift ι (Sentence.quote_isSemiformula₀ φ) (Sentence.shift_quote φ)

noncomputable def translatedSentence (φ : ArithmeticSentence) : FFL.FirstOrder.Sentence Target :=
  Classical.choose (OpenTuring.Arithmetic.Craig.Language.sentence_of_closedCode _ (kaxP ι φ) (translation_closed ι φ))

theorem translatedSentence_spec (φ : ArithmeticSentence) :
    kaxP ι φ = Rewriting.emb (translatedSentence ι φ) :=
  Classical.choose_spec (OpenTuring.Arithmetic.Craig.Language.sentence_of_closedCode _ (kaxP ι φ) (translation_closed ι φ))

theorem translatedSentence_quote (φ : ArithmeticSentence) :
    (⌜translatedSentence ι φ⌝ : Nat) = kax ι (⌜φ⌝ : Nat) := by
  rw [Sentence.quote_def,← translatedSentence_spec,quote_kaxP]

variable (U : Theory Target) [U.Δ₁]

noncomputable def certificateFormula : 𝚫ᴬ₁.Semisentence 2 :=
  .mkDelta
    (.mkSigma “source evidence. ∃ target, !(translationGraph ι) target source ∧
      !(proof U).sigma evidence target”)
    (.mkPi “source evidence. ∀ target, !(translationGraph ι) target source →
      !(proof U).pi evidence target”)

theorem certificate_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚫ᴬ₁-Relation (fun source evidence : M => Proof U evidence (kax ι source))
      via certificateFormula ι U := .mk <| by
  have check (out source : M) :
      (translationGraph ι).val.Evalb ![out,source] ↔ out = kax ι source :=
    (translation_defined ι (M := M)).iff
  have same (w t : M) : (proof U).pi.val.Evalb ![w,t] ↔ Proof U w t :=
    (Proof.defined (T := U) (V := M)).proper.iff' _ |>.trans Proof.defined.iff
  constructor <;> intro v <;> simp [certificateFormula,check,same]

noncomputable def certificates : OpenTuring.Arithmetic.Craig.CertificateCheck :=
  ⟨certificateFormula ι U,fun M _ _ => (certificate_defined ι U (M := M)).proper⟩

/-- The ordinary axiom predicate, before adding Craig padding. -/
noncomputable def translatedConsequences (T : Theory Target) : ArithmeticTheory :=
  {φ | T ⊢ translatedSentence ι φ}

theorem certificate_iff (φ : ArithmeticSentence) (n : Nat) :
    (certificates ι U).formula.val.Evalb ![(⌜φ⌝ : Nat), n] ↔
      Proof U n (⌜translatedSentence ι φ⌝ : Nat) := by
  rw [translatedSentence_quote]
  exact (certificate_defined ι U (M := Nat)).df ![(⌜φ⌝ : Nat), n]

/-- Preserve the actual graph of proof checking. No extra existential
enumeration or change of certificate codes is needed. -/
noncomputable def presentation : CertifiedPresentation (translatedConsequences ι U) where
  certificates := certificates ι U
  certified φ := by
    change U ⊢ translatedSentence ι φ ↔ _
    simp only [certificate_iff]
    exact provable_iff_provable.symm

noncomputable def theory : ArithmeticTheory := (presentation ι U).padded

noncomputable instance : (theory ι U).Δ₁ :=
  Craig.Language.paddedTheory_delta1 ℒₒᵣ (certificates ι U)

theorem admitted_certificate (φ : ArithmeticSentence) (evidence : Nat)
    (checked : Proof U evidence (⌜translatedSentence ι φ⌝ : Nat)) :
    theory ι U ⊢ φ :=
  Craig.Language.proves_of_certificate ℒₒᵣ (certificates ι U) φ evidence
    ((certificate_iff ι U φ evidence).mpr checked)

theorem theory_admits {φ : ArithmeticSentence} (translated : U ⊢ translatedSentence ι φ) :
    theory ι U ⊢ φ :=
  (presentation ι U).proves_axiom translated

end OpenTuring.Arithmetic.Interpretation.Companion
