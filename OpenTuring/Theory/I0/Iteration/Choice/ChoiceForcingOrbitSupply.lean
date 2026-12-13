module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOrbitAssertion
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundCutoffs

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each ordinal of the critical orbit retains rank reflection after
every ground forcing whose conditions and order belong to its rank. -/
theorem orbit_small_forcing_supply [Countable V] {height κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (o : ClassOrbit height κ s j) (seq : Seq s) :
    ∀ n ∈ (ω : V), IndestructibleReflection height (znth s n) := by
  have cutoffs := RankGround.orbit_inaccessible elem o
  have reg {k : V} (hk : Iteration.Inaccessible k) : RegularLength k := fun a ha _ fn =>
    RankGround.bound_on_small hk (OpenTuring.SetTheory.Rank.ordinal_subset_level hk.1.toOrdinal _ ha) fn
  have base : Iteration.Inaccessible κ := o.first ▸ cutoffs 0 zero_mem_ω
  apply indestructible_orbit elem o seq base.2.1 (RankGround.critical_closed elem o.criticalOrdinal.toOrdinal o.rises o.fixed) (reg base)
  intro b hb
  let β := (o.heightOrdinal.of_mem hb).toOrdinal
  let γ := o.heightOrdinal.toOrdinal
  let crit := o.criticalOrdinal.toOrdinal
  have small : max β crit < γ := max_lt_iff.mpr ⟨hb,o.below⟩
  obtain ⟨n,hn,next⟩ := o.cofinal (max β crit).val small
  have big := cutoffs n hn
  let μ := big.1.toOrdinal
  have high : max β crit < μ := next
  have one : (1 : V) ∈ μ.val := big.1.toIsTransitive.transitive _ big.2.1 _ (by simp)
  exact ⟨μ,lt_of_le_of_lt (le_max_left β crit) high,o.stages n hn,regular_length_succ_closed μ one (reg big),
    reg big,lt_of_le_of_lt (le_max_right β crit) high⟩

end OpenTuring.SetTheory.Forcing.RankForcing
