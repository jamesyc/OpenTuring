module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingFixedStages
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterSchedule

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem outer_row_agreement (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i)) (k : Points height) (hk : k ∈ len.val) :
    k.val ∈ domain W ∧ value W k.val = (value w k).val := by
  let e := MembershipEndEmbedding.rankInclusion height
  have rawOrd : IsOrdinal len.val.val := e.map_ordinal _ len.ordinal
  have lh : rawOrd.toOrdinal < height := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff rawOrd.toOrdinal height).mp len.val.property
  have kh := height.ordinal.toIsTransitive.transitive _ lh _ (show k.val ∈ len.val.val from hk)
  have bigDom : k.val ∈ domain W := (congrArg (fun t : V => k.val ∈ t) (domain_eq_of_mem_function fn)).mpr kh
  exact ⟨bigDom,(atW _ kh).trans
    (congrArg Subtype.val (scheduleRow_of_history seq (fun i h => rows i (dom ▸ h)) (dom.symm ▸ hk)).symm)⟩

theorem outer_width_agreement (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i)) (k : Points height) (hk : k ∈ len.val) :
    value (priorWidths W) k.val = (value (priorWidths w) k).val := by
  let e := MembershipEndEmbedding.rankInclusion height
  obtain ⟨bigDom,same⟩ := outer_row_agreement height seed fn atW seq len dom rows k hk
  change value W k.val = e.toEmbedding (value w k) at same
  change value (priorWidths W) k.val = e.toEmbedding (value (priorWidths w) k)
  rw [widths_at bigDom,widths_at (dom.symm ▸ hk),same,e.map_pi1,e.map_pi2,e.map_pi2]

/-- Below its last index, the support computed from the outer schedule
is exactly the support of the original rank-ground schedule. This
identifies both direct and inverse cut decisions on every prefix. -/
theorem outer_cut_agreement (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i)) (k : Points height) (hk : k ∈ len.val) :
    value (priorCutoffs W) k.val = (value (priorCutoffs w) k).val ∧
      (k.val ∈ finalCuts W ↔ k ∈ finalCuts w) := by
  let e := MembershipEndEmbedding.rankInclusion height
  have smallDom := dom.symm ▸ hk
  obtain ⟨bigDom,same⟩ := outer_row_agreement height seed fn atW seq len dom rows k hk
  change value W k.val = e.toEmbedding (value w k) at same
  have flag : value (flags W) k.val = e.toEmbedding (value (flags w) k) := by
    rw [flags_at bigDom,flags_at smallDom,same,e.map_pi2,e.map_pi2,e.map_pi2]
  have cut : value (priorCutoffs W) k.val = e.toEmbedding (value (priorCutoffs w) k) := by
    rw [ranks_at bigDom,ranks_at smallDom,same,e.map_pi1,e.map_pi2]
  have within {T : Type} [SetStructure T] [Nonempty T] [T↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (u t : T) (ht : t ∈ domain u) :
      t ∈ finalCuts u ↔ value (flags u) t ≠ ∅ := by
    rw [finalCuts,cutSet_reads]
    have ne : t ≠ domain u := fun eq => mem_irrefl _ (eq ▸ ht)
    simp [ht,ne]
  refine ⟨cut,(within _ _ bigDom).trans (Iff.trans ?_ (within _ _ smallDom).symm)⟩
  rw [flag,← e.map_empty]
  exact not_congr e.toEmbedding.injective.eq_iff

/-- The successor posets and orders read by the actual outer flat
iteration have rank below each orbit cutoff at all earlier indices. -/
theorem outer_columns_below_orbit (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j) (orbit : OpenTuring.Theory.I0.Iteration.ClassOrbit height.val κ s j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Points height) (seedIn : seed.val ∈ cumulativeLevel κ)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {n : V} (hn : n ∈ (ω : V)) {i : V} (hi : i ∈ znth s n) :
    value (posets (posets W)) i ∈ cumulativeLevel (znth s n) ∧
      value (orders (posets W)) i ∈ cumulativeLevel (znth s n) := by
  let e := MembershipEndEmbedding.rankInclusion height
  have big := orbit_inaccessible elem orbit n hn
  have ih := height.ordinal.toIsTransitive.transitive _ (orbit.stages n hn) _ hi
  let point : Points height := ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ ih⟩
  have ordinal : IsOrdinal point := by
    let P (x : V) := x ∈ cumulativeLevel height.val
    letI : TransitiveClass P := ⟨fun {_ _} ha hb => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ ha _ hb,by unfold P; definability⟩
    letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points height))
    letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    exact (TransitiveClass.ordinal_iff (P := P) point).mpr (height.ordinal.of_mem ih)
  let idx := ordinal.toOrdinal
  obtain ⟨Q,o,ν,γ,flag,raw⟩ := scheduleRow_record seed idx
  have inside := orbit_schedule_row_closure height elem orbit seed seedIn n hn point hi
  have eq : e.toEmbedding (scheduleRow seed point) =
      (⟨(⟨Q.val,o.val⟩ₖ : V),(⟨ν.val,(⟨γ.val,flag.val⟩ₖ : V)⟩ₖ : V)⟩ₖ : V) := by
    apply (congrArg e.toEmbedding raw).trans
    change e.toEmbedding (⟨(⟨Q,o⟩ₖ : Points height),(⟨ν,(⟨γ,flag⟩ₖ : Points height)⟩ₖ : Points height)⟩ₖ : Points height) = _
    rw [e.map_kpair,e.map_kpair,e.map_kpair,e.map_kpair]
    rfl
  have tr := OpenTuring.SetTheory.Rank.level_transitive big.1.toOrdinal
  have rawIn := (congrArg (fun z : V => z ∈ cumulativeLevel (znth s n)) eq).mp inside
  have fields := OpenTuring.SetTheory.Graphs.pair_components_in tr (OpenTuring.SetTheory.Graphs.pair_components_in tr rawIn).1
  have iw : i ∈ domain W := (congrArg (fun D : V => i ∈ D) (domain_eq_of_mem_function fn)).mpr ih
  have cuts := stage_columns_at iw
  have rowEq := (atW i ih).trans eq
  simpa only [cuts.1,cuts.2,rowEq,kpair.π₁_kpair,kpair.π₂_kpair] using (show Q.val ∈ cumulativeLevel (znth s n) ∧ o.val ∈ cumulativeLevel (znth s n) from fields)

/-- Once each internally bounded schedule has admissible rows, its
single outer table has cutoff supremum exactly λ. No sequence of
entire forcing extensions is needed to compute this supremum. -/
theorem outer_cutoff_supremum (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    (total : ∀ len : Ordinal (Points height), ∃ w : Points height, Seq w ∧ domain w = len.val ∧
      (∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i)) ∧
      ∀ i ∈ len.val, IsOrdinal (value (priorCutoffs w) i) ∧ widthAt seed (priorCutoffs (w ↾ i)) i ∈ value (priorCutoffs w) i) :
    ⋃ˢ range (priorCutoffs W) = height.val := by
  let e := MembershipEndEmbedding.rankInclusion height
  let P (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass P := ⟨fun {_ _} ha hb => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have row (i : V) (hi : i ∈ height.val) :
      i ∈ value (priorCutoffs W) i ∧ value (priorCutoffs W) i ∈ height.val := by
    let slot : Points height := ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩
    let idx := ((TransitiveClass.ordinal_iff (P := P) slot).mpr (height.ordinal.of_mem hi)).toOrdinal
    obtain ⟨w,seq,len,steps,valid⟩ := total idx.succ
    have matchCut := (outer_cut_agreement height seed fn atW seq idx.succ len steps slot idx.lt_succ).1
    have low := (schedule_cutoffs_grow idx.succ seq len valid slot idx.lt_succ).1
    have ord := e.map_ordinal _ (valid slot idx.lt_succ).1
    have bound := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff ord.toOrdinal height).mp (value (priorCutoffs w) slot).property
    rw [matchCut]
    exact ⟨low,bound⟩
  letI := IsFunction.of_mem fn
  have len := domain_eq_of_mem_function fn
  have seq : Seq W := ⟨inferInstance,height.val,len,height.ordinal⟩
  have r := (priorCutoffs_restriction seq len (subset_refl height.val)).2
  have full : W ↾ height.val = W := IsFunction.restrict_eq_self W height.val (subset_of_eq len)
  rw [full] at r
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨c,hc,xc⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,hi,rfl⟩ := (r c).mp hc
    exact height.ordinal.toIsTransitive.transitive _ (row i hi).2 _ xc
  · intro hx
    exact mem_sUnion_iff.mpr ⟨_,(r _).mpr ⟨x,hx,rfl⟩,(row x hx).1⟩

end OpenTuring.SetTheory.Forcing.Iteration
