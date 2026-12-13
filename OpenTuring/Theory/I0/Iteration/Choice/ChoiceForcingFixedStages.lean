module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGeneric
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleClosure
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleGrowth

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement OpenTuring.Theory.I0.Iteration
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each orbit index occurring in the constructed rank-ground schedule
is a direct limit at the supremum of its own earlier cutoffs. -/
theorem orbit_direct_stages (height : Ordinal V) {critical sequence : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val critical sequence j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Points height) (smallSeed : seed.val ∈ cumulativeLevel critical)
    (length k : Ordinal (Points height)) {w : Points height} (seq : Seq w) (len : domain w = length.val)
    (rows : ∀ i ∈ length.val, value w i = scheduleStep seed (w ↾ i))
    (valid : ∀ i ∈ length.val, IsOrdinal (value (priorCutoffs w) i) ∧
      widthAt seed (priorCutoffs (w ↾ i)) i ∈ value (priorCutoffs w) i)
    {n : V} (hn : n ∈ (ω : V)) (kAt : k.val.val = znth sequence n) (fits : k < length) :
    ⋃ˢ range (priorCutoffs (w ↾ k.val)) = k.val ∧ k.val ∈ finalCuts w := by
  let inc := MembershipEndEmbedding.rankInclusion height
  have big := RankGround.orbit_inaccessible elem orbit n hn
  have inner := RankGround.inaccessible_in_rank height k.val ((congrArg Inaccessible kAt).mpr big)
  have reg : RegularLength k.val := fun a ha _ fn => bound_on_small inner (OpenTuring.SetTheory.Rank.ordinal_subset_level k _ ha) fn
  have one : (1 : Points height) ∈ k.val := k.ordinal.toIsTransitive.transitive _ inner.2.1 _ (by simp)
  apply direct_stage_of_cutoff_closure length k fits seq len rows valid _ inner (RankForcing.regular_length_succ_closed k one reg)
  intro i hi
  have early := length.ordinal.toIsTransitive.transitive _ fits _ hi
  have valRow := scheduleRow_of_history seq (fun t ht => rows t (len ▸ ht)) (len.symm ▸ early)
  obtain ⟨stage,ν,μ,flag,shape⟩ : ∃ stage ν μ flag, value w i = stageRecord stage ν μ flag :=
    ⟨_,_,_,_,rows i early⟩
  have raw := orbit_schedule_row_closure height elem orbit seed smallSeed n hn i
    ((congrArg (fun z : V => i.val ∈ z) kAt).mp hi)
  have pos : inc.toEmbedding (stageRecord stage ν μ flag) ∈ cumulativeLevel (znth sequence n) :=
    (congrArg (fun r : Points height => r.val ∈ cumulativeLevel (znth sequence n)) (valRow.symm.trans shape)).mp raw
  change inc.toEmbedding (⟨stage,(⟨ν,(⟨μ,flag⟩ₖ : Points height)⟩ₖ : Points height)⟩ₖ : Points height) ∈ cumulativeLevel (znth sequence n) at pos
  rw [inc.map_kpair,inc.map_kpair] at pos
  have tr := OpenTuring.SetTheory.Rank.level_transitive big.1.toOrdinal
  have low := (pair_components_in tr (pair_components_in tr pos).2).1
  have cut : value (priorCutoffs w) i = ν := by
    rw [ranks_at (len.symm ▸ early),shape,stageRecord,kpair.π₂_kpair,kpair.π₁_kpair]
  have ord := inc.map_ordinal _ (cut ▸ (valid i early).1)
  have less := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ord.toOrdinal big.1.toOrdinal).mp low
  change (value (priorCutoffs w) i).val ∈ k.val.val
  rw [cut,kAt]
  exact less

end OpenTuring.SetTheory.Forcing.Iteration
