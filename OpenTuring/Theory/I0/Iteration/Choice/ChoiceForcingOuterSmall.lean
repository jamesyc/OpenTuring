module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterHistory

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.MembershipEndEmbedding OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A full flat thread is a subset of the lower rank: its index
and coordinate name are both in that rank. -/
theorem outer_full_poset_subset (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {schedule : V} (fn : schedule ∈ cumulativeLevel height.val ^ height.val) :
    limitPoset (posets (posets schedule)) (finalCuts schedule) height.val ⊆
      cumulativeLevel height.succ.val := by
  let e := rankInclusion height
  letI := IsFunction.of_mem fn
  have dom := domain_eq_of_mem_function fn
  rw [OpenTuring.SetTheory.Rank.level_succ]
  intro p hp
  have thread := mem_limit.mp hp
  letI := thread.fn
  apply mem_power_iff.mpr
  intro z hz
  obtain ⟨i,iDom,x,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (IsFunction.mem_function p) z hz)
  have iIn : i ∈ height.val := thread.length ▸ iDom
  have xEq : value p i = x := value_of_entry hz
  have entry := thread.legal i iIn
  let row : Points height := ⟨value schedule i,(mem_of_mem_functions fn (function_value_entry fn iIn)).2⟩
  let conditions : Points height := kpair.π₁ (kpair.π₁ row)
  have same : e.toEmbedding conditions = value (posets (posets schedule)) i := by
    rw [(stage_columns_at (dom.symm ▸ iIn)).1]
    change e.toEmbedding (kpair.π₁ (kpair.π₁ row)) = kpair.π₁ (kpair.π₁ (value schedule i))
    rw [e.map_pi1,e.map_pi1]; rfl
  obtain ⟨pair,_,pairEq⟩ := (e.mem_image_iff (coordinate p i) conditions).mp (same.symm ▸ entry)
  have nameEq : e.toEmbedding (kpair.π₂ pair) = x := by
    rw [e.map_pi2,← pairEq]
    simpa only [coordinate,kpair.π₂_kpair] using xEq
  have xIn : x ∈ cumulativeLevel height.val := nameEq ▸ (kpair.π₂ pair).property
  exact RelativeHierarchy.pair_at_limit height closed (OpenTuring.SetTheory.Rank.ordinal_subset_level height i iIn) xIn

end OpenTuring.SetTheory.Forcing.Iteration
