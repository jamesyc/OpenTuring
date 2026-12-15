module
public import OpenTuring.Theory.NF.ArithmeticInterpretation.Companion
public import OpenTuring.Arithmetic.NativePA.BoundedSyntax

/-! The companion uses the same arithmetic truth as the original bounded
NF reading. Both positive and negative proofs of a closed bounded sentence
therefore pass to the effective companion without changing the claim. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.Logic.Membership.Foundation
open OpenTuring.Arithmetic.Interpretation

variable {V : Type} [SetStructure V] [Nonempty V]
    (model : SetModel (fun x y : V => x ∈ y))

include model in
theorem bounded_translated_models (p : L_arith.Sentence) :
    V↓[ℒₛₑₜ] ⊧ Companion.translatedSentence interpretation (ofBoundedSentence p) ↔
      V↓[ℒₛₑₜ] ⊧ toFoundation (arithmeticSentence p) := by
  let := model.canonicalNaturals.paStructure model
  let : Fact (PAM model.canonicalNaturals.Carrier ⊨ OpenTuring.Arithmetic.Model.PA) :=
    ⟨model.canonicalNaturals_paModel⟩
  let env : Nat → V := fun _ => Classical.choice ‹Nonempty V›
  exact (models_translated model (ofBoundedSentence p)).trans
    ((ofBoundedSentence_ordered (A := PAM model.canonicalNaturals.Carrier) p).trans
      ((arithmeticSentence_eval model p env).symm.trans
        (toFoundation_models (arithmeticSentence p) env).symm))

include model in
theorem bounded_translated_neg_models (p : L_arith.Sentence) :
    V↓[ℒₛₑₜ] ⊧ Companion.translatedSentence interpretation (∼ofBoundedSentence p) ↔
      V↓[ℒₛₑₜ] ⊧ ∼toFoundation (arithmeticSentence p) := by
  let := numberStructure model
  have positive := (models_translated model (ofBoundedSentence p)).symm.trans
    (bounded_translated_models model p)
  exact (models_translated model (∼ofBoundedSentence p)).trans
    (by simpa [models_iff] using not_congr positive)

variable (U : SetTheory) [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] [𝗘𝗤 ℒₛₑₜ ⪯ U]

theorem bounded_absorb {p : L_arith.Sentence}
    (proof : U ⊢ toFoundation (arithmeticSentence p)) : companion U ⊢ ofBoundedSentence p := by
  apply Companion.theory_admits
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  exact (bounded_translated_models model p).mpr (models_of_provable valid proof)

theorem bounded_absorb_neg {p : L_arith.Sentence}
    (proof : U ⊢ ∼toFoundation (arithmeticSentence p)) : companion U ⊢ ∼ofBoundedSentence p := by
  apply Companion.theory_admits
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  exact (bounded_translated_neg_models model p).mpr (models_of_provable valid proof)

end OpenTuring.Theory.NF.ArithmeticInterpretation
