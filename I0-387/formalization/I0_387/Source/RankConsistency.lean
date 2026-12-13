module
public import I0_387.Source.RankHighPoint
public import OpenTuring.SetTheory.Choice.DirectedFamilies
public import I0_387.Source.NativeSoundness
public import I0_387.Source.ProofTranslation
public import OpenTuring.SetTheory.Rank.FoundationRankChoice

/-! Standard soundness of the searched calculus in rank-choice models. -/
public section
namespace I0_387.Source
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0_387Native OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Choice

theorem no_refutation_of_rank_consistency (h : Consistent rankChoiceTheory) :
    ¬ CalculusConfig.revised.Prov (1 : Nat) := by
  intro proof
  apply consistent_iff_unprovable_bot.mp h
  apply SetTheory.complete.{0}
  intro V _ _ model
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := rankChoiceTheory) model
  have dc := models_iff_pointed.mp (model.models_set (show pointedSentence ∈ rankChoiceTheory from .inr (.inl rfl)))
  have rank := model.models_set (show rankEmbeddingSentence ∈ rankChoiceTheory from .inr (.inr rfl))
  exact False.elim (NativeSoundness.revised_no_standard_refutation (fun v =>
    (choice_iff (fun x y : V => x ∈ y) mem_irrefl v).mpr (directed_of_pointed dc))
    (fun v => (rank387_iff (fun x y : V => x ∈ y) mem_irrefl v).mpr (rankSpec_of_models_rank_embedding rank)) proof)

theorem searched_consistent_of_rank_consistency (h : Consistent rankChoiceTheory) :
    Consistent CalculusConfig.revised.searchedTheory :=
  CalculusConfig.revised.searched_consistent_iff.mpr (no_refutation_of_rank_consistency h)

end I0_387.Source
