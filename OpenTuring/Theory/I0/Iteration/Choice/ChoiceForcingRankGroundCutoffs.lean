module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGround
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.Cutoffs

@[expose] public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Forcing.Iteration OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem orbit_inaccessible {height critical s : V} {j : V → V} (elem : Elementary (· ∈ ·) j)
    (o : ClassOrbit height critical s j) : ∀ n ∈ (ω : V), Inaccessible (znth s n) := by
  have := (inaccessible_defines (V := V)).to_definable
  apply naturalNumber_induction (fun n => Inaccessible (znth s n)) (by definability)
  · rw [o.first]
    let κ := o.criticalOrdinal.toOrdinal
    exact ⟨o.criticalOrdinal,omega_below_critical elem κ o.rises o.fixed,fun a ha g fn =>
      critical_bounds_rank_maps elem κ o.rises o.fixed (o.criticalOrdinal.of_mem ha).toOrdinal ha fn⟩
  · intro n hn ih
    exact o.shift n hn ▸ (SetTheoryMap.relation elem inaccessible_defines ![znth s n]).mp ih

theorem bound_on_small {k A g : V} (big : Inaccessible k) (small : A ∈ cumulativeLevel k)
    (fn : g ∈ k ^ A) : ∃ b ∈ k, range g ⊆ b := by
  obtain ⟨β,hβ,sub⟩ := (mem_cumulativeLevel big.1.toOrdinal).mp small
  by_cases pop : IsNonempty A
  · obtain ⟨p,projection,onto⟩ := subset_retraction sub pop
    obtain ⟨b,hb,bound⟩ := big.2.2 β hβ (compose p g) (compose_function projection fn)
    have same := compose_onto (mem_function_range_of_mem_function fn) onto rfl
    exact ⟨b,hb,same ▸ bound⟩
  · refine ⟨∅,big.1.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω,fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := mem_range_iff.mp hy
    exact (pop ⟨x,(mem_of_mem_functions fn hx).1⟩).elim

/-- Inside a transitive rank model of ZF the internal definition of
inaccessible uses that rank's own power sets and function graphs. -/
theorem inaccessible_in_rank (γ : Ordinal V) [Nonempty (Points γ)] [(Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (k : Points γ) (big : Inaccessible k.val) : Inaccessible k := by
  let P (x : V) := x ∈ cumulativeLevel γ.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (OpenTuring.SetTheory.Rank.level_transitive γ).transitive _ ha _ hb,
    by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points γ))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points γ)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e : OpenTuring.SetTheory.MembershipEndEmbedding (Points γ) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq.symm ▸ h⟩ }
  have omegaIn : P (ω : V) := TransitiveClass.mem k.property big.2.1
  have omegaEq := TransitiveClass.omega_val (P := P) omegaIn
  have ord := (TransitiveClass.ordinal_iff (P := P) k).mpr big.1
  refine ⟨ord,show (ω : Points γ).val ∈ k.val from omegaEq.symm ▸ big.2.1,?_⟩
  intro β hβ g fn
  let idx := (ord.of_mem hβ).toOrdinal
  let K := big.1.toOrdinal
  have subset : (cumulativeLevel β).val ⊆ cumulativeLevel β.val := OpenTuring.SetTheory.Forcing.RankForcing.map_level_subset e idx
  have small : (cumulativeLevel β).val ∈ cumulativeLevel k.val :=
    subset_small K (OpenTuring.SetTheory.Rank.level_in_level K (show β.val ∈ k.val from hβ)) subset
  obtain ⟨b,hb,rangeBound⟩ := bound_on_small big small ((class_function_iff (P := P) g _ k).mp fn)
  let t : Points γ := ⟨b,TransitiveClass.mem k.property hb⟩
  exact ⟨t,hb,(TransitiveClass.subset_iff (P := P) (range g) t).mpr ((class_range_val (P := P) g).symm ▸ rangeBound)⟩

end OpenTuring.Theory.I0.Iteration.RankGround
