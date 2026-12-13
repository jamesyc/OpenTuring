module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingFullBoost
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrbitSupply

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (SuccClosed)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.SetTheory.Forcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.Theory.I0.Iteration RankGround OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.RankStage
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- Above any proposed width and the whole initial forcing, an actual
orbit cutoff is inaccessible in the rank ground and retains full rank
reflection in every intermediate generic extension. -/
theorem cofinal_generic_cutoff (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (γ : Ordinal (Points height)) {Q o one : Points height} (laws : Iteration.OrderLaws Q o one) :
    ∃ δ : Ordinal (Points height), γ < δ ∧ Iteration.Inaccessible δ.val ∧
      ∀ H : GroundGeneric Q (Refines o),
        letI := generic_extension_zf laws.2.1 H laws.1 laws.2.2.1 laws.2.2.2
        ReflectsAllRanks (check laws.2.1 H laws.1 one δ.val) := by
  let P (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let width := ((TransitiveClass.ordinal_iff (P := P) γ.val).mp γ.ordinal).toOrdinal
  have wh : width < height := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff width height).mp γ.val.property
  obtain ⟨a,ha,qs⟩ := (mem_cumulativeLevel height).mp Q.property
  obtain ⟨b,hb,os⟩ := (mem_cumulativeLevel height).mp o.property
  let α := (height.ordinal.of_mem ha).toOrdinal
  let β := (height.ordinal.of_mem hb).toOrdinal
  let bound := max (max α β) width
  have bh : bound < height := max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨ha,hb⟩,wh⟩
  obtain ⟨n,hn,above⟩ := orbit.cofinal bound.val bh
  have cutoffs := orbit_inaccessible elem orbit
  have big := cutoffs n hn
  let old := big.1.toOrdinal
  have above' : bound < old := above
  have greater : α < old ∧ β < old ∧ width < old := by simpa only [bound,max_lt_iff,and_assoc] using above'
  let d : Points height := ⟨old.val,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ (orbit.stages n hn)⟩
  have actual := inaccessible_in_rank height d big
  refine ⟨actual.1.toOrdinal,greater.2.2,actual,fun H => ?_⟩
  have q : Q.val ∈ cumulativeLevel old.val := (mem_cumulativeLevel old).mpr ⟨a,greater.1,qs⟩
  have order : o.val ∈ cumulativeLevel old.val := (mem_cumulativeLevel old).mpr ⟨b,greater.2.1,os⟩
  have omegaIn : Ordinal.ω (V := V) < height :=
    lt_trans (show Ordinal.ω (V := V) < old from big.2.1) (show old < height from orbit.stages n hn)
  apply rank_ground_generic_cutoff height closed omegaIn (δ := d) (orbit_small_forcing_supply elem orbit seq n hn) q order laws H
  intro x xh
  let ξ := (height.ordinal.of_mem xh).toOrdinal
  obtain ⟨m,hm,high⟩ := orbit.cofinal (max ξ α).val (max_lt_iff.mpr ⟨xh,ha⟩ : max ξ α < height)
  have big' := cutoffs m hm
  let μ := big'.1.toOrdinal
  have bounds := max_lt_iff.mp (show max ξ α < μ from high)
  have reg : RegularLength μ.val := fun i hi _ fn => bound_on_small big' (OpenTuring.SetTheory.Rank.ordinal_subset_level μ i hi) fn
  have oneIn : (1 : V) ∈ μ.val := big'.1.toIsTransitive.transitive _ big'.2.1 _ (by simp)
  exact ⟨μ,bounds.1,orbit.stages m hm,regular_length_succ_closed μ oneIn reg,reg,
    (mem_cumulativeLevel μ).mpr ⟨a,bounds.2,qs⟩⟩

end OpenTuring.SetTheory.Forcing.RankForcing
