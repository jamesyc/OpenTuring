module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularBounds

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem witness_clock (γ δ start : Ordinal V) (low : γ < δ) (base : start < δ)
    (big : Iteration.Inaccessible δ.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed δ)
    (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ∃ s ∈ δ.val ^ γ.val, (∀ i ∈ γ.val, start.val ∈ value s i) ∧
      ∀ i ∈ γ.val, ∀ j ∈ γ.val, i ∈ j → value s i ∈ value s j ∧
        ∀ x ∈ cumulativeLevel (value s i), (∃ y ∈ cumulativeLevel δ.val, R x y) →
          ∃ y ∈ cumulativeLevel (value s j), R x y := by
  let step (a b : V) := ∀ x ∈ cumulativeLevel a, (∃ y ∈ cumulativeLevel δ.val, R x y) →
    ∃ y ∈ cumulativeLevel b, R x y
  let next (s b : V) := start.val ∈ b ∧ ∀ a ∈ range s, a ∈ b ∧ step a b
  have defNext : ℒₛₑₜ-relation[V] next := by
    have := cumulativeLevel_defined (V := V)
    unfold next step
    definability
  let graph := boundedRelationGraph (historySpace γ.val δ.val) δ.val next defNext
  have total (i : V) (hi : i ∈ γ.val) (f : V) (fn : f ∈ δ.val ^ i) :
      ∃ b ∈ δ.val, OpenTuring.SetTheory.Coding.AssignmentCode.At (fun x y : V => x ∈ y) graph f b := by
    obtain ⟨d,hd,cap⟩ := inaccessible_regular δ big i (δ.ordinal.toIsTransitive.transitive _ low _ hi) f fn
    obtain ⟨e,he,small⟩ := inaccessible_witness_bound δ big closed R defined hd
    let d' := (δ.ordinal.of_mem hd).toOrdinal
    let e' := (δ.ordinal.of_mem he).toOrdinal
    let m := max start (max d' e')
    have bound : m < δ := max_lt base (max_lt (show d' < δ from hd) (show e' < δ from he))
    refine ⟨m.succ.val,closed _ bound,(at_iff_mem_kpair _ _ _).mpr
      (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨i,hi,fn⟩,closed _ bound,?_⟩)⟩
    refine ⟨lt_of_le_of_lt (le_max_left ..) m.lt_succ,fun a ha => ?_⟩
    have ad : (d'.ordinal.of_mem (cap a ha)).toOrdinal < d' := cap a ha
    have dm : d' ≤ m := (le_max_left ..).trans (le_max_right ..)
    have em : e' ≤ m := (le_max_right ..).trans (le_max_right ..)
    refine ⟨(ad.trans_le dm).trans m.lt_succ,fun x hx hit => ?_⟩
    obtain ⟨y,hy,yes⟩ := small x (cumulativeLevel_mono (le_of_lt ad) x hx) hit
    exact ⟨y,cumulativeLevel_mono (em.trans (le_of_lt m.lt_succ)) y hy,yes⟩
  have idFn := identity_mem_function δ.val
  have onto : range (identity δ.val) = δ.val := mem_ext_iff.mpr fun y =>
    ⟨range_subset_of_mem_function idFn y,fun hy => mem_range_of_kpair_mem (kpair_mem_identity_iff.mpr ⟨hy,rfl⟩)⟩
  obtain ⟨s,fn,branch⟩ := history_choice_on_of_enumeration γ δ idFn onto graph ⟨start.val,base⟩ total
  letI := IsFunction.of_mem fn
  have atIndex (i : V) (hi : i ∈ γ.val) : next (s ↾ i) (value s i) :=
    (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
      (branch i hi _ ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn hi))))).2.2
  exact ⟨s,fn,fun i hi => (atIndex i hi).1,fun i hi j hj ij =>
    (atIndex j hj).2 _ (mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨function_value_entry fn hi,ij⟩))⟩

end OpenTuring.SetTheory.Forcing
