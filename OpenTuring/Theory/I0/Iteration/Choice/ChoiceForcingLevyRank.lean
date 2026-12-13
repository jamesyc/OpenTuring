module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallDomains
public import OpenTuring.SetTheory.Classes.Coded.Sequences

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Regularity bounds the ranks of all entries in a small condition.
Consequently a map fixing the critical rank fixes the entire small filter. -/
theorem levy_condition_in_rank_of_short_bounds (γ μ : Ordinal V) (low : γ < μ)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed μ) (bounds : ∀ a ∈ γ.val, ∀ f ∈ μ.val ^ a, ∃ b ∈ μ.val, range f ⊆ b) {p : V}
    (hp : p ∈ levy γ.val (cumulativeLevel μ.val)) : p ∈ cumulativeLevel μ.val := by
  obtain ⟨typed,fp,⟨α,hα,g,gf,onto⟩,allowed⟩ := mem_levy.mp hp
  letI := fp
  letI := IsFunction.of_mem gf
  let row (i : V) : V := ⟨value g i,value p (value g i)⟩ₖ
  have edge (i : V) (hi : i ∈ α) : row i ∈ p := by
    have key := (mem_of_mem_functions gf (function_value_entry gf hi)).2
    obtain ⟨y,hy⟩ := mem_domain_iff.mp key
    simpa only [row,value_of_entry hy] using hy
  have small (i : V) (hi : i ∈ α) : row i ∈ cumulativeLevel μ.val := by
    obtain ⟨k,hk,y,hy,eq⟩ := mem_prod_iff.mp (typed _ (edge i hi))
    obtain ⟨j,hj,x,hx,rfl⟩ := mem_prod_iff.mp hk
    obtain ⟨u,hu,yu⟩ := mem_sUnion_iff.mp hy
    rw [eq]
    exact RelativeHierarchy.pair_at_limit μ closed
      (RelativeHierarchy.pair_at_limit μ closed (OpenTuring.SetTheory.Rank.ordinal_subset_level μ _ (μ.ordinal.toIsTransitive.transitive _ low _ hj)) hx)
      ((OpenTuring.SetTheory.Rank.level_transitive μ).transitive _ hu _ yu)
  let rel (i b : V) := b ∈ μ.val ∧ row i ⊆ cumulativeLevel b
  have defRel : ℒₛₑₜ-relation[V] rel := by
    have := cumulativeLevel_defined (V := V)
    unfold rel row
    definability
  obtain ⟨F,defF,choose⟩ := definable_ordinal_selector rel defRel
  have bound (i : V) (hi : i ∈ α) : rel i (F i) := by
    obtain ⟨b,hb,h⟩ := (mem_cumulativeLevel μ).mp (small i hi)
    exact ((choose i).resolve_right (fun no => no.1 ⟨b,μ.ordinal.of_mem hb,hb,h⟩)).2.1
  let f := functionGraphOver α F defF
  have ff : f ∈ μ.val ^ α := functionGraphOver_function _ _ _ _ fun i hi => (bound i hi).1
  obtain ⟨β,hβ,all⟩ := bounds α hα f ff
  let δ := (μ.ordinal.of_mem hβ).toOrdinal
  refine (mem_cumulativeLevel μ).mpr ⟨δ.succ.val,closed δ hβ,fun z hz => ?_⟩
  obtain ⟨k,hk,y,hy,rfl⟩ := mem_prod_iff.mp (typed z hz)
  obtain ⟨i,hit⟩ := mem_range_iff.mp (onto.symm ▸ mem_domain_of_kpair_mem hz)
  have hi := (mem_of_mem_functions gf hit).1
  have smaller := all _ (mem_range_of_kpair_mem ((functionGraphOver_apply α F defF i _).mpr ⟨hi,rfl⟩))
  have equal : row i = (⟨k,y⟩ₖ : V) := by simp only [row,value_of_entry hit,value_of_entry hz]
  rw [← equal,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  exact subset_trans (bound i hi).2 (cumulativeLevel_mono (show (μ.ordinal.of_mem (bound i hi).1).toOrdinal ≤ δ from le_of_lt smaller))

theorem levy_condition_in_critical_rank (γ μ : Ordinal V) (low : γ < μ)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed μ) (regular : RegularLength μ.val) {p : V}
    (hp : p ∈ levy γ.val (cumulativeLevel μ.val)) : p ∈ cumulativeLevel μ.val :=
  levy_condition_in_rank_of_short_bounds γ μ low closed
    (fun a ha => regular a (μ.ordinal.toIsTransitive.transitive _ low _ ha)) hp

end OpenTuring.SetTheory.Forcing
