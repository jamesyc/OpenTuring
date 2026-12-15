module
public import OpenTuring.Theory.NF.ArithmeticInterpretation.BoundedSentences
public import OpenTuring.Theory.NF.FinitePresentation.WK.CantorianInternal

/-! Optional full-CS composition of the pure-NF arithmetic companion. This
module transports the actual source theory and its exact bounded arithmetic
sentences. The pure companion has no dependency on this extension. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA
open OpenTuring.Logic.Membership.Foundation
open OpenTuring.Theory.NF.FinitePresentation

noncomputable abbrev theory : ArithmeticTheory := companion Foundation.withCStheory

theorem source_consistent (consistent : withCS.Consistent) :
    FFL.Entailment.Consistent Foundation.withCStheory := by
  apply consistent_iff_unprovable_bot.mpr
  intro proof
  apply consistent
  exact Foundation.withCS_to_nf (⟨.bot,trivial⟩ : OpenTuring.Logic.Membership.Sentence) proof

theorem consistent (h : withCS.Consistent) : FFL.Entailment.Consistent theory :=
  companion_consistent _ (source_consistent h)

theorem extends_pa : 𝗣𝗔 ⪯ theory := companion_extends_pa _

theorem absorb {p : L_arith.Sentence} (proof : withCS.Derives (arithmeticSentence p).formula) :
    theory ⊢ ofBoundedSentence p :=
  bounded_absorb _ (Foundation.withCS_of_nf (arithmeticSentence p) proof)

theorem absorb_neg {p : L_arith.Sentence}
    (proof : withCS.Derives (OpenTuring.Logic.Membership.Neg (arithmeticSentence p).formula)) :
    theory ⊢ ∼ofBoundedSentence p := by
  apply bounded_absorb_neg Foundation.withCStheory
  apply Foundation.withCS_complete
  intro V _ _ model
  let env : Nat → V := fun _ => Classical.choice ‹Nonempty V›
  have negative := OpenTuring.Logic.Membership.Theory.provable_valid _
    (csModel_iff_assignmentValid.mp model).2 proof env
  have impossible : ¬V↓[ℒₛₑₜ] ⊧ toFoundation (arithmeticSentence p) :=
    fun positive => negative ((toFoundation_models (arithmeticSentence p) env).mp positive)
  simpa [models_iff] using impossible

theorem internal_refutation_to_finite
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable theory (^⊥ : M)) :
    Bootstrapping.Provable FiniteAxioms.theory (^⊥ : M) :=
  WK.internal_withCS_refutation (ArithmeticInterpretation.internal_refutation _ proof)

end OpenTuring.Theory.NF.ArithmeticInterpretation.Cantorian
