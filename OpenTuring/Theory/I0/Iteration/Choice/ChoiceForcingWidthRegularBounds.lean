module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyRank
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCutoffs

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem inaccessible_regular (δ : Ordinal V) (big : Iteration.Inaccessible δ.val) :
    RegularLength δ.val := fun a ha _ fn =>
  RankGround.bound_on_small big (OpenTuring.SetTheory.Rank.ordinal_subset_level δ _ ha) fn

/-- A bounded set of requests for witnesses in the inaccessible rank admits
a common bound on the ranks of the witnesses, even with external parameters. -/
theorem inaccessible_witness_bound (δ : Ordinal V) (big : Iteration.Inaccessible δ.val)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed δ) (R : V → V → Prop) (defR : ℒₛₑₜ-relation[V] R)
    {a : V} (ha : a ∈ δ.val) :
    ∃ b ∈ δ.val, ∀ x ∈ cumulativeLevel a, (∃ y ∈ cumulativeLevel δ.val, R x y) →
      ∃ y ∈ cumulativeLevel b, R x y := by
  let test (x b : V) := b ∈ δ.val ∧ ∃ y ∈ cumulativeLevel b, R x y
  have defTest : ℒₛₑₜ-relation[V] test := by
    have := cumulativeLevel_defined (V := V)
    unfold test
    definability
  obtain ⟨F,defF,pick⟩ := definable_ordinal_selector test defTest
  have ord (x : V) : F x ∈ δ.val := by
    rcases pick x with ok | no
    · exact ok.2.1.1
    · exact no.2 ▸ δ.ordinal.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
  let f := functionGraphOver (cumulativeLevel a) F defF
  have fn : f ∈ δ.val ^ cumulativeLevel a := functionGraphOver_function _ _ _ _ fun x _ => ord x
  obtain ⟨b,hb,all⟩ := RankGround.bound_on_small big (OpenTuring.SetTheory.Rank.level_in_level δ ha) fn
  refine ⟨b,hb,fun x hx ⟨y,hy,hit⟩ => ?_⟩
  obtain ⟨t,ht,sub⟩ := (mem_cumulativeLevel δ).mp hy
  let t' := (δ.ordinal.of_mem ht).toOrdinal
  have inside : y ∈ cumulativeLevel t'.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact sub
  have ok := (pick x).resolve_right fun no =>
    no.1 ⟨t'.succ.val,t'.succ.ordinal,closed t' ht,y,inside,hit⟩
  obtain ⟨w,hw,read⟩ := ok.2.1.2
  have small := all _ (mem_range_of_kpair_mem ((functionGraphOver_apply _ F defF x _).mpr ⟨hx,rfl⟩))
  exact ⟨w,cumulativeLevel_mono (show (δ.ordinal.of_mem (ord x)).toOrdinal ≤ (δ.ordinal.of_mem hb).toOrdinal from le_of_lt small) _ hw,read⟩

end OpenTuring.SetTheory.Forcing
