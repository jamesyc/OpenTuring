module
public import OpenTuring.Theory.NF.ArithmeticInterpretation.Companion
public import OpenTuring.Arithmetic.NativePA.BoundedSyntax
public import OpenTuring.Logic.RefutationForcing

/-! The arithmetic companion reads the same bounded arithmetic sentences
as the public finite-cardinal interpretation of pure NF. This bridge permits
second-incompleteness arguments for concrete arithmetic events without
changing the displayed membership sentence or assuming standard models. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Interpretation OpenTuring.Arithmetic.NativePA
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.Logic.Membership.Foundation

variable {V : Type} [SetStructure V] [Nonempty V]
variable (model : SetModel (fun x y : V => x ∈ y))

theorem bounded_reading (p : L_arith.Sentence) (env : Nat → V) :
    letI := numberStructure model
    (Numbers model)↓[ℒₒᵣ] ⊧ ofBoundedSentence p ↔
      OpenTuring.Logic.Membership.eval (fun x y : V => x ∈ y) (arithmeticSentence p).formula env := by
  let := model.canonicalNaturals.paStructure model
  let : Fact (PAM model.canonicalNaturals.Carrier ⊨ OpenTuring.Arithmetic.Model.PA) :=
    ⟨model.canonicalNaturals_paModel⟩
  exact (ofBoundedSentence_ordered p).trans (arithmeticSentence_eval model p env).symm

variable (U : SetTheory) [U.Δ₁] [FinitePresentation.Foundation.theory ⪯ U] [𝗘𝗤 ℒₛₑₜ ⪯ U]

theorem companion_of_bounded {p : L_arith.Sentence}
    (proof : U ⊢ toFoundation (arithmeticSentence p)) :
    companion U ⊢ ofBoundedSentence p := by
  apply Companion.theory_admits
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  let := numberStructure model
  apply (models_translated model _).mpr
  apply (bounded_reading model p (fun _ => Classical.choice ‹Nonempty V›)).mpr
  exact (toFoundation_models (arithmeticSentence p) _).mp (models_of_provable valid proof)

theorem companion_of_negative_bounded {p : L_arith.Sentence}
    (proof : U ⊢ ∼toFoundation (arithmeticSentence p)) :
    companion U ⊢ ∼ofBoundedSentence p := by
  apply Companion.theory_admits
  apply SetTheory.complete
  intro V _ _ valid
  let model := FinitePresentation.Foundation.models_theory_iff.mp
    (models_of_subtheory (T := FinitePresentation.Foundation.theory) valid)
  let := numberStructure model
  apply (models_translated model _).mpr
  have negative : ¬V↓[ℒₛₑₜ] ⊧ toFoundation (arithmeticSentence p) := by
    simpa [models_iff] using models_of_provable valid proof
  have absent : ¬(Numbers model)↓[ℒₒᵣ] ⊧ ofBoundedSentence p := by
    intro present
    exact negative ((toFoundation_models (arithmeticSentence p) _).mpr
      ((bounded_reading model p (fun _ => Classical.choice ‹Nonempty V›)).mp present))
  simpa [models_iff] using absent

theorem negative_unprovable_of_forcing (consistent : FFL.Entailment.Consistent U)
    (p : L_arith.Sentence)
    (forces : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      Bootstrapping.Provable (companion U) (^⊥ : M) → M↓[ℒₒᵣ] ⊧ ofBoundedSentence p) :
    ¬U ⊢ ∼toFoundation (arithmeticSentence p) := by
  let : FFL.Entailment.Consistent (companion U) := companion_consistent U consistent
  let : 𝗣𝗔 ⪯ companion U := companion_extends_pa U
  intro proof
  exact OpenTuring.Logic.negative_unprovable_of_refutation_forcing (companion U)
    (ofBoundedSentence p) forces (companion_of_negative_bounded U proof)

end OpenTuring.Theory.NF.ArithmeticInterpretation
