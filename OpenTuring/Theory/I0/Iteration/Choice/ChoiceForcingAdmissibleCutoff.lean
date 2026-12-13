module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCofinalCutoff
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CutoffBoost

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.Theory.I0.Iteration RankGround RankForcing OpenTuring.SetTheory.OrdinalChoice
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- For an initial forcing with regular width in its short-DC generics,
an admissible inaccessible cutoff exists in the actual rank ground. -/
theorem admissible_rank_cutoff (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (γ : Ordinal (Points height)) {Q o one : Points height} (laws : OrderLaws Q o one)
    (naturals : (ω : Points height) ⊆ γ.val)
    (regular : ∀ H : GroundGeneric Q (Refines o),
      letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
      let g := check laws.2.1 H laws.1 one γ.val
      (∀ i ∈ g, HistoryChoice i) → RegularLength g) :
    ∃ δ : Ordinal (Points height), Admissible Q o one γ.val δ.val := by
  obtain ⟨δ,before,big,reflects⟩ := cofinal_generic_cutoff height elem orbit seq closed γ laws
  have oneIn : (1 : Points height) ∈ γ.val := naturals _ (by simp)
  refine ⟨δ,admissible_of_levy_boost laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 γ δ before big oneIn ?_⟩
  intro H
  letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  let c := checkEmbedding laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
  let g := (c.map_ordinal γ.val γ.ordinal).toOrdinal
  let d := (c.map_ordinal δ.val δ.ordinal).toOrdinal
  dsimp only
  intro short
  have reg := regular H short
  have ωsub : (ω : GenericExtension laws.2.1 H laws.1) ⊆ g.val := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := (c.mem_image_iff n ω).mp ((congrArg (fun z => n ∈ z) c.map_omega).mpr hn)
    exact (c.mem_iff _ _).mpr (naturals _ hi)
  exact ⟨reg,levy_forces_history_choice g d ((c.mem_iff _ _).mpr before) (reflects H)
    (regular_length_succ_closed g (ωsub _ (by simp)) reg) reg ωsub (fun β hβ => short β.val hβ)⟩

end OpenTuring.SetTheory.Forcing.Iteration
