module
public import I0_387.Source.RankConsistency
public import I0_387.Source.RankModels
public import OpenTuring.Arithmetic.Interpretation.CompanionTransport
public import OpenTuring.FirstOrder.MembershipLanguage
public import OpenTuring.Arithmetic.Interpretation.AxStep
public import OpenTuring.Logic.Refutation
public import OpenTuring.SetTheory.Rank.FoundationIncompleteness

/-! Gödel's second theorem applied to the emitted proof search. -/
@[expose] public section
namespace I0_387.Source.RankModels
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Rank I0_387Native

theorem checker_of_refutation {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (proof : Bootstrapping.Provable companion (^⊥ : M)) : CalculusConfig.revised.Prov (1 : M) := by
  let reader := WellFoundedReader.reader
  have occupied : CalculusConfig.revised.searchedTheory ⊢ ∃¹ reader.mark := by
    apply SetTheory.complete.{0}
    intro V _ _ _
    exact ⟨Classical.arbitrary V,trivial⟩
  exact CalculusConfig.revised.searched_refutation_iff.mp
    (Companion.refutation reader interpretation_facts (OpenTuring.Arithmetic.Interpretation.marker_sequent reader occupied) proof)

theorem companion_consistent (h : Consistent rankChoiceTheory) : Consistent companion :=
  consistent_iff_unprovable_bot.mpr fun contradiction =>
    no_refutation_of_rank_consistency h (checker_of_refutation (provable_iff_provable.mpr contradiction))

/-- A PA implication out of the emitted refutation predicate suffices for
unprovability of the translated nonoccurrence claim in the rank theory. -/
theorem unprovable_negation {φ : ArithmeticSentence}
    (implies : 𝗣𝗔 ⊢ CalculusConfig.revised.refutable.val 🡒 φ)
    (consistency : Consistent rankChoiceTheory) : rankChoiceTheory ⊬ ∼(arithmeticTranslation.translate φ) := by
  apply rankChoice_nonhalting_unprovable (companion_consistent consistency) (fun _ => admits_rank_arithmetic)
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ model
  have force := models_of_provable model implies
  simp [models_iff, Semiformula.Realize] at force ⊢
  intro absent
  apply OpenTuring.Logic.models_consistency_of_refutation_implies (M := M) companion _ absent
  exact fun proof => force (CalculusConfig.revised.refutable_eval.mpr (checker_of_refutation proof))

end I0_387.Source.RankModels
