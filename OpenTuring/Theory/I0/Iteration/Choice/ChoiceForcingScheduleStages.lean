module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularSchedule
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularSuccessor
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FirstCutoff
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualClosure

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice RankGround OpenTuring.Theory.I0.Iteration

attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- At a genuine successor, the width is the preceding inaccessible
cutoff. Admissibility transfers short DC to that stage, and the rank
bound on the preceding forcing gives regularity. -/
theorem schedule_successor_stage (seed len i : Ordinal V)
    {w : V} (seq : Seq w) (dom : domain w = len.val)
    (rows : ∀ t ∈ len.val, value w t = scheduleStep seed.val (w ↾ t))
    (hi : i.succ < len)
    (h : History (finalCuts w) (priorWidths w) (priorCutoffs w) len.val)
    (readWidth : ∀ t ∈ len.val, value (priorWidths w) t = widthAt seed.val (priorCutoffs (w ↾ t)) t) :
    let Q := fun t => limitPoset (posets h.graph) (finalCuts w) t
    let R := fun t => limitOrder (posets h.graph) (orders h.graph) (finalCuts w) t
    (∀ t ∈ i.succ.val, (ω : V) ⊆ value (priorWidths w) t) →
    (∀ t ∈ i.succ.val, Admissible (Q t) (R t) (topThread t) (value (priorWidths w) t) (value (priorCutoffs w) t) ∧
      ForcesShort (Q t) (R t) (topThread t) (value (priorWidths w) t) ∧
      ForcesRegular (Q t) (R t) (topThread t) (value (priorWidths w) t)) →
    ∀ (laws : OrderLaws (Q i.succ.val) (R i.succ.val) (topThread i.succ.val))
      (G : GroundGeneric (Q i.succ.val) (Refines (R i.succ.val))),
      letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
      let g := check laws.2.1 G laws.1 (topThread i.succ.val) (value (priorWidths w) i.succ.val)
      (∀ t ∈ g, HistoryChoice t) ∧ RegularLength g := by
  dsimp only
  intro naturals past laws G
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  have early : i < len := lt_trans i.lt_succ hi
  have fits : i.succ ≤ len := le_of_lt hi
  have positive (k : V) (hk : k ∈ i.succ.val) : (∅ : V) ∈ value (priorWidths w) k :=
    naturals k hk _ empty_mem_ω
  have nc := zero_not_finalCuts (seed := seed.val) (w := w) fun t ht => rows t (dom ▸ ht)
  have inv := finalCuts_excludes_successor len seq dom (fun t ht => rows t (dom ▸ ht)) i
  have previous := past i.val i.lt_succ
  let δ := previous.1.1.1.toOrdinal
  let γ := (δ.ordinal.of_mem previous.1.2.1).toOrdinal
  have read : value (priorWidths w) i.succ.val = δ.val := by
    rw [readWidth _ hi,widthAt_successor]
    exact (priorCutoffs_restriction seq dom fits).1 _ i.lt_succ
  have short := h.successor_short_of_admissible nc i fits inv positive previous.1 previous.2.1
  have sourceLaws := h.order_laws_below nc i (le_of_lt early) fun k hk => positive k (i.lt_succ.le k hk)
  have forcingSmall := h.schedule_initial_poset_small seq dom rows readWidth i early
    (fun k hk => ⟨(past k hk).1.1,(past k hk).1.2.1⟩) (fun k hk => positive k (i.lt_succ.le k hk))
  have regular := h.successor_width_regular nc i γ δ fits inv positive rfl rfl previous.1.2.1
    (naturals i.val i.lt_succ) previous.1.1 forcingSmall (fun H =>
      ⟨(forcesRegular_iff sourceLaws γ.val).mp previous.2.2 H,
        (forcesShort_iff sourceLaws.2.1 sourceLaws.1 sourceLaws.2.2.1 sourceLaws.2.2.2 γ.val).mp previous.2.1 H⟩) G
  rw [read]
  exact ⟨(forcesShort_iff laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 δ.val).mp short G,regular⟩

/-- The least-cutoff schedule is total in the rank ground. Successor
widths come from admissibility and small forcing. At a limit the
earlier admissible widths give actual closed quotients. -/
theorem rank_schedule_total (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val) (seedRegular : RegularLength seed.val)
    (seedShort : ∀ t ∈ seed.val, HistoryChoice t) (len : Ordinal (Points height)) :
    ∃ w : Points height, Seq w ∧ domain w = len.val ∧
      (∀ t ∈ len.val, value w t = scheduleStep seed.val (w ↾ t)) ∧
      ∃ h : History (finalCuts w) (priorWidths w) (priorCutoffs w) len.val,
        h.graph = posets w ∧ ∀ t ∈ len.val,
          let Q := limitPoset (posets h.graph) (finalCuts w) t
          let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts w) t
          let γ := value (priorWidths w) t
          let δ := value (priorCutoffs w) t
          γ = widthAt seed.val (priorCutoffs (w ↾ t)) t ∧ Admissible Q R (topThread t) γ δ ∧
            ForcesShort Q R (topThread t) γ ∧ ForcesRegular Q R (topThread t) γ := by
  apply rank_schedule_total_of_stages height elem orbit seq closed seed nat seedRegular seedShort len
  intro w sw dom rows i hi nz h _ reads
  dsimp only
  intro naturals past full G
  classical
  by_cases successor : ∃ k : Ordinal (Points height), i = k.succ
  · obtain ⟨k,rfl⟩ := successor
    exact schedule_successor_stage seed len k sw dom rows hi h reads naturals past full G
  have positive : (⊥ : Ordinal (Points height)) < i :=
    bot_lt_iff_ne_bot.mpr (fun eq => nz (congrArg Ordinal.val eq))
  have limit : OpenTuring.SetTheory.Rank.SuccClosed i := by
    intro k hk
    have le : k.succ ≤ i := fun t ht => by
      rcases mem_succ_iff.mp ht with rfl | earlier
      · exact hk
      · exact i.ordinal.toIsTransitive.transitive _ hk _ earlier
    exact lt_of_le_of_ne le (fun eq => successor ⟨k,eq.symm⟩)
  have pop (t : Points height) (ht : t ∈ i.val) : (∅ : Points height) ∈ value (priorWidths w) t :=
    naturals t ht _ empty_mem_ω
  have active (t : Points height) (ht : t ∈ i.val) :
      Inaccessible (value (priorCutoffs w) t) ∧ value (priorWidths w) t ∈ value (priorCutoffs w) t :=
    ⟨(past t ht).1.1,(past t ht).1.2.1⟩
  have ord (t : Points height) (ht : t ∈ i.val) : IsOrdinal (value (priorWidths w) t) :=
    (active t ht).1.1.of_mem (active t ht).2
  have grow := schedule_cutoffs_grow_below (seed := seed.val) len i sw dom hi.le
    (fun t ht => ⟨(active t ht).1.1,(reads t (hi.le t ht)) ▸ (active t ht).2⟩)
  have nc := zero_not_finalCuts (seed := seed.val) (w := w) fun t ht => rows t (dom ▸ ht)
  refine h.schedule_limit_width_of_closed_tails (seed := seed.val) i hi sw dom rows reads positive limit pop
    (fun t ht => ⟨(past t ht).1,(past t ht).2.1⟩) full G ?_
  intro γ a ha low
  have aCut := active a.val ha
  have high : γ.val ∈ value (priorCutoffs w) a.val := aCut.1.1.toIsTransitive.transitive _ aCut.2 _ low
  have before (k : Ordinal (Points height)) (hk : k < i) (ak : a ≤ k) : γ.val ∈ value (priorWidths w) k.val := by
    rcases eq_or_lt_of_le ak with rfl | lt
    · exact low
    have early := i.ordinal.toIsTransitive.transitive _ hk
    rw [reads k.val (lt_trans hk hi)]
    exact widthAt_bounds_cutoffs (seed := seed.val) len k sw dom (le_of_lt (lt_trans hk hi))
      (fun t ht => (active t (early t ht)).1.1)
      (fun t ht => (grow t (early t ht)).2) a.val lt _ high
  refine h.closed_tail_factor nc ha.le hi.le γ pop full G ord ?_ ?_
  · intro c hc oc ci ca
    let d := oc.toOrdinal
    have ad : a < d := lt_of_not_ge ca
    have big := finalCuts_inaccessible len d sw dom (subset_trans ci hi.le) (fun t ht => rows t (dom ▸ ht)) hc
      (fun t ht => (grow t (ci t ht)).1) (fun t ht => (grow t (ci t ht)).2)
    refine ⟨big.1,big.1.1.toIsTransitive.transitive _ (big.2 _ ad) _ high,?_⟩
    exact h.initial_poset_small nc a d (le_of_lt (lt_trans ha hi)) ad big.1 fun k hk =>
      let ki := i.ordinal.toIsTransitive.transitive _ ha _ hk
      ⟨(active k ki).1.1,big.2 k (d.ordinal.toIsTransitive.transitive _ ad _ hk),
        (active k ki).2,pop k ki⟩
  · intro β le k hk ak
    let row := h.order_laws_below nc k (le_of_lt (lt_trans hk hi)) fun t ht =>
      pop t (i.ordinal.toIsTransitive.transitive _ hk _ ht)
    try dsimp only
    intro K
    letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
    let e := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
    let width := (ord k.val hk).toOrdinal
    let d := (e.map_ordinal (value (priorWidths w) k.val) (ord k.val hk)).toOrdinal
    let α := (e.map_ordinal β.val β.ordinal).toOrdinal
    change AdmitsUnions d α
    have low' : β < width := lt_of_le_of_lt le (show γ < width from before k hk ak)
    have below : α < d := Ordinal.lt_def.mpr ((e.mem_iff _ _).mpr (Ordinal.lt_def.mp low'))
    have q := (past k.val hk).2
    have reg := (forcesRegular_iff row width.val).mp q.2 K
    have dc := (forcesShort_iff row.2.1 row.1 row.2.2.1 row.2.2.2 width.val).mp q.1 K α.val (Ordinal.lt_def.mp below)
    have empty := (e.mem_iff (∅ : Points height) width.val).mpr (pop k.val hk)
    rw [e.map_empty] at empty
    refine ⟨reg,?_,below,dc⟩
    rw [zero_def]
    change (∅ : GenericExtension row.2.1 K row.1) ∈ e.toEmbedding width.val
    exact empty

end OpenTuring.SetTheory.Forcing.Iteration
