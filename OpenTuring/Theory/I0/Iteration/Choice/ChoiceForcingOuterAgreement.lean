module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterCuts
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankQuotient

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (height : Ordinal V) [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem rank_graph_reads (p i : Points height) :
    (p ∈ range p ^ i ↔ p.val ∈ range p.val ^ i.val) ∧
    (p ∈ range p ^ i → ∀ k ∈ i, (value p k).val = value p.val k.val ∧
      (coordinate p k).val = coordinate p.val k.val) := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have function : p ∈ range p ^ i ↔ p.val ∈ range p.val ^ i.val := by
    have typed := class_function_iff (P := U) p i (range p)
    rw [class_range_val (P := U)] at typed
    exact typed
  refine ⟨function,fun fn k hk => ?_⟩
  let e := MembershipEndEmbedding.rankInclusion height
  letI : IsFunction p.val := IsFunction.of_mem (function.mp fn)
  have hit : (⟨k.val,(value p k).val⟩ₖ : V) ∈ p.val :=
    (e.edge_iff p k (value p k)).mpr (function_value_entry fn hk)
  have val : (value p k).val = value p.val k.val := (value_of_entry hit).symm
  have restr := class_restrict_val (P := U) fn k
  refine ⟨val,?_⟩
  change e.toEmbedding (⟨p ↾ k,value p k⟩ₖ : Points height) = _
  rw [e.map_kpair]
  exact congrArg₂ (fun a b : V => (⟨a,b⟩ₖ : V)) restr val

/-- The flat thread predicate is absolute between a transitive rank and
the outer universe when the row columns and the cuts through that
index agree. -/
private theorem rank_thread_iff (i : Ordinal (Points height)) {S C : Points height} {T D : V}
    (steps : ∀ k ∈ i.val, (value S k).val = value T k.val)
    (cuts : ∀ c : Ordinal (Points height), c ≤ i → (c.val.val ∈ D ↔ c.val ∈ C))
    (p : Points height) :
    Thread S C i.val p ↔ Thread T D i.val.val p.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := MembershipEndEmbedding.rankInclusion height
  have read := rank_graph_reads height p i.val
  constructor
  · intro h
    have smallFn : p ∈ range p ^ i.val := h.length ▸ IsFunction.mem_function p (hf := h.fn)
    have bigFn := read.1.mp smallFn
    refine ⟨IsFunction.of_mem bigFn,domain_eq_of_mem_function bigFn,?_,?_⟩
    · intro k hk
      let idx : Points height := ⟨k,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ i.val.property _ hk⟩
      have same := (read.2 smallFn idx hk).2
      change coordinate p.val idx.val ∈ value T idx.val
      rw [← same,← steps idx hk]
      exact (e.mem_iff _ _).mpr (h.legal idx hk)
    · intro c hc oc fits
      let d : Points height := ⟨c,RankGround.subset_small height i.val.property fits⟩
      let dc := ((TransitiveClass.ordinal_iff (P := U) d).mpr oc).toOrdinal
      have le : dc ≤ i := (TransitiveClass.subset_iff (P := U) d i.val).mpr fits
      obtain ⟨β,hβ,quiet⟩ := h.support d ((cuts dc le).mp hc) dc.ordinal le
      refine ⟨β.val,hβ,fun k hk late => ?_⟩
      let idx : Points height := ⟨k,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ d.property _ hk⟩
      rw [← (read.2 smallFn idx (le idx hk)).1]
      exact (congrArg e.toEmbedding (quiet idx hk late)).trans e.map_empty
  · intro h
    have bigFn : p.val ∈ range p.val ^ i.val.val := h.length ▸ IsFunction.mem_function p.val (hf := h.fn)
    have smallFn := read.1.mpr bigFn
    refine ⟨IsFunction.of_mem smallFn,domain_eq_of_mem_function smallFn,?_,?_⟩
    · intro k hk
      apply (e.mem_iff _ _).mp
      have same := (read.2 smallFn k hk).2
      change (coordinate p k).val ∈ (value S k).val
      rw [same,steps k hk]
      exact h.legal k.val hk
    · intro c hc oc fit
      let dc := oc.toOrdinal
      have bound := (TransitiveClass.subset_iff (P := U) c i.val).mp fit
      obtain ⟨β,hβ,quiet⟩ := h.support c.val ((cuts dc fit).mpr hc) (e.map_ordinal c oc) bound
      let d : Points height := ⟨β,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ c.property _ hβ⟩
      refine ⟨d,hβ,fun k hk late => e.toEmbedding.injective ?_⟩
      change (value p k).val = e.toEmbedding ∅
      rw [(read.2 smallFn k (fit k hk)).1,e.map_empty]
      exact quiet k.val hk late

/-- Exact agreement of the bounded forcing triple. All outer candidates
are already in the rank, so the absoluteness of the thread predicate
identifies the entire poset and its order. -/
theorem rank_limit_order_agreement (i : Ordinal (Points height)) {S O C : Points height} {T R D : V}
    (rows : ∀ k ∈ i.val, (value S k).val = value T k.val ∧ (value O k).val = value R k.val)
    (cuts : ∀ c : Ordinal (Points height), c ≤ i → (c.val.val ∈ D ↔ c.val ∈ C))
    (small : ∀ p ∈ limitPoset T D i.val.val, p ∈ cumulativeLevel height.val) :
    (limitPoset S C i.val).val = limitPoset T D i.val.val ∧
      (limitOrder S O C i.val).val = limitOrder T R D i.val.val ∧
      (topThread i.val).val = topThread i.val.val := by
  let e := MembershipEndEmbedding.rankInclusion height
  have cond (p : Points height) : p ∈ limitPoset S C i.val ↔ p.val ∈ limitPoset T D i.val.val :=
    mem_limit.trans ((rank_thread_iff height i (fun k hk => (rows k hk).1) cuts p).trans mem_limit.symm)
  have pos : (limitPoset S C i.val).val = limitPoset T D i.val.val := by
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      let q : Points height := ⟨p,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ (limitPoset S C i.val).property _ hp⟩
      exact (cond q).mp hp
    · intro hp
      let q : Points height := ⟨p,small p hp⟩
      exact (cond q).mpr hp
  have edge (p q : Points height) (hp : p ∈ limitPoset S C i.val) (hq : q ∈ limitPoset S C i.val)
      (k : Points height) (hk : k ∈ i.val) :
      Refines (value O k) (coordinate p k) (coordinate q k) ↔
        Refines (value R k.val) (coordinate p.val k.val) (coordinate q.val k.val) := by
    have fp : p ∈ range p ^ i.val := (mem_limit.mp hp).length ▸ IsFunction.mem_function p (hf := (mem_limit.mp hp).fn)
    have fq : q ∈ range q ^ i.val := (mem_limit.mp hq).length ▸ IsFunction.mem_function q (hf := (mem_limit.mp hq).fn)
    have read := e.edge_iff (value O k) (coordinate p k) (coordinate q k)
    change Refines (value O k).val (coordinate p k).val (coordinate q k).val ↔ _ at read
    have pRead := (rank_graph_reads height p i.val).2 fp k hk
    have qRead := (rank_graph_reads height q i.val).2 fq k hk
    rw [(rows k hk).2,pRead.2,qRead.2] at read
    exact read.symm
  refine ⟨pos,?_,?_⟩
  · apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := (e.mem_image_iff z (limitOrder S O C i.val)).mp hz
      obtain ⟨p,hp,q,hq,rfl,valid⟩ := mem_limitOrder.mp hy
      rw [e.map_kpair]
      exact mem_limitOrder.mpr ⟨p.val,(cond p).mp hp,q.val,(cond q).mp hq,rfl,fun k hk => by
        let t : Points height := ⟨k,(OpenTuring.SetTheory.Rank.level_transitive height).transitive _ i.val.property _ hk⟩
        exact (edge p q hp hq t hk).mp (valid t hk)⟩
    · intro hz
      obtain ⟨p,hp,q,hq,rfl,valid⟩ := mem_limitOrder.mp hz
      let p' : Points height := ⟨p,small _ hp⟩
      let q' : Points height := ⟨q,small _ hq⟩
      have hp' := (cond p').mpr hp
      have hq' := (cond q').mpr hq
      apply (e.edge_iff (limitOrder S O C i.val) p' q').mpr
      exact mem_limitOrder.mpr ⟨p',hp',q',hq',rfl,fun k hk => (edge p' q' hp' hq' k hk).mpr (valid k.val hk)⟩
  · change e.toEmbedding (i.val ×ˢ ({∅} : Points height)) = i.val.val ×ˢ ({∅} : V)
    rw [e.map_product,e.map_singleton,e.map_empty]; rfl

theorem outer_successor_columns_agreement (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i))
    (k : Points height) (hk : k ∈ len.val) :
    (value (posets (posets w)) k).val = value (posets (posets W)) k.val ∧
      (value (orders (posets w)) k).val = value (orders (posets W)) k.val := by
  let e := MembershipEndEmbedding.rankInclusion height
  obtain ⟨bigDom,same⟩ := outer_row_agreement height seed fn atW seq len dom rows k hk
  change value W k.val = e.toEmbedding (value w k) at same
  have cols := stage_columns_at (dom.symm ▸ hk)
  have bigCols := stage_columns_at bigDom
  constructor
  · change e.toEmbedding (value (posets (posets w)) k) = _
    rw [cols.1,bigCols.1,same,e.map_pi1,e.map_pi1]
  · change e.toEmbedding (value (orders (posets w)) k) = _
    rw [cols.2,bigCols.2,same,e.map_pi2,e.map_pi1]

/-- The prefix of the fixed outer table presents exactly the forcing,
order, top, and ordinal labels of its computed bounded rank history. -/
theorem outer_prefix_agreement (seed : Points height)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    {w : Points height} (seq : Seq w) (len : Ordinal (Points height)) (dom : domain w = len.val)
    (rows : ∀ i ∈ len.val, value w i = scheduleStep seed (w ↾ i))
    (i : Ordinal (Points height)) (hi : i < len)
    (small : ∀ p ∈ limitPoset (posets (posets W)) (finalCuts W) i.val.val, p ∈ cumulativeLevel height.val) :
    (limitPoset (posets (posets w)) (finalCuts w) i.val).val =
      limitPoset (posets (posets W)) (finalCuts W) i.val.val ∧
    (limitOrder (posets (posets w)) (orders (posets w)) (finalCuts w) i.val).val =
      limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) i.val.val ∧
    (topThread i.val).val = topThread i.val.val ∧
    value (priorWidths W) i.val.val = (value (priorWidths w) i.val).val ∧
    value (priorCutoffs W) i.val.val = (value (priorCutoffs w) i.val).val := by
  have agrees (k : Points height) (hk : k ∈ i.val) :=
    outer_successor_columns_agreement height seed fn atW seq len dom rows k
      (len.ordinal.toIsTransitive.transitive _ hi _ hk)
  have cut (c : Ordinal (Points height)) (le : c ≤ i) : c.val.val ∈ finalCuts W ↔ c.val ∈ finalCuts w :=
    (outer_cut_agreement height seed fn atW seq len dom rows c.val (lt_of_le_of_lt le hi)).2
  obtain ⟨pos,order,top⟩ := rank_limit_order_agreement height i agrees cut small
  exact ⟨pos,order,top,outer_width_agreement height seed fn atW seq len dom rows i.val hi,
    (outer_cut_agreement height seed fn atW seq len dom rows i.val hi).1⟩

end OpenTuring.SetTheory.Forcing.Iteration
