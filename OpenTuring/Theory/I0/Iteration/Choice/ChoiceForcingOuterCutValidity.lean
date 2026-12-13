module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterHistory

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage RankForcing OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The graph of each function tested at a bounded inaccessible cutoff
is itself in the larger transitive rank. -/
theorem rank_inaccessible_ascends (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ωIn : (ω : V) ∈ cumulativeLevel height.val) {k : Points height} (big : Inaccessible k) :
    Inaccessible k.val := by
  let U (z : V) := z ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := MembershipEndEmbedding.rankInclusion height
  let tr := OpenTuring.SetTheory.Rank.level_transitive height
  have omegaEq := TransitiveClass.omega_val (P := U) ωIn
  refine ⟨e.map_ordinal k big.1,omegaEq ▸ (show (ω : Points height).val ∈ k.val from big.2.1),?_⟩
  intro a ha p fn
  let b : Points height := ⟨a,tr.transitive _ k.property _ ha⟩
  let β := (big.1.of_mem (show b ∈ k from ha)).toOrdinal
  let X := cumulativeLevel b
  let B := X ×ˢ k
  have level : X.val = cumulativeLevel a := rank_level_value height β
  have box : B.val = cumulativeLevel a ×ˢ k.val := (e.map_product X k).trans
    (congrArg (fun T : V => T ×ˢ k.val) level)
  let q : Points height := ⟨p,RankGround.subset_small height B.property (box.symm ▸ subset_prod_of_mem_function fn)⟩
  have qf : q ∈ k ^ X := (class_function_iff (P := U) q X k).mpr (level.symm ▸ fn)
  obtain ⟨bound,hb,small⟩ := big.2.2 b ha q qf
  have rangeEq : (range q).val = range p := class_range_val (P := U) q
  exact ⟨bound.val,hb,rangeEq ▸ (TransitiveClass.subset_iff (P := U) (range q) bound).mp small⟩

/-- The outer cutoff column has its computed length and growth.
Marked direct cuts lie strictly below λ and bound all earlier ranks. -/
theorem outer_cutoff_validity [Countable V] (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val)
    (seedRegular : RegularLength seed.val) (seedShort : ∀ t ∈ seed.val, HistoryChoice t)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val) :
    ⋃ˢ range (priorCutoffs W) = height.val ∧
      (∀ i ∈ height.val, Inaccessible (value (priorCutoffs W) i) ∧
        value (priorWidths W) i ∈ value (priorCutoffs W) i ∧ i ∈ value (priorCutoffs W) i ∧
        (∀ t ∈ i, value (priorCutoffs W) t ∈ value (priorCutoffs W) i) ∧
        ∀ t ∈ i, value (priorCutoffs W) t ⊆ value (priorWidths W) i) ∧
      ∀ c ∈ finalCuts W, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value (priorCutoffs W) t ∈ c := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  have small0 := orbit_inaccessible elem orbit 0 zero_mem_ω
  have ωlow : (ω : V) ∈ height.val := height.ordinal.toIsTransitive.transitive _ (orbit.stages 0 zero_mem_ω) _ small0.2.1
  have ωIn := OpenTuring.SetTheory.Rank.ordinal_subset_level height (ω : V) ωlow
  have total := rank_schedule_total height elem orbit seq closed seed nat seedRegular seedShort
  have sup := outer_cutoff_supremum height seed.val fn atW fun len => by
    obtain ⟨w,sw,dom,rows,h,graph,each⟩ := total len
    exact ⟨w,sw,dom,rows,fun t ht => ⟨(each t ht).2.1.1.1,(each t ht).1 ▸ (each t ht).2.1.2.1⟩⟩
  have notbig : ¬Inaccessible height.val := by
    intro big
    let read (n : V) := znth s n
    have d : ℒₛₑₜ-function₁[V] read := by unfold read; definability
    let f := functionGraphOver (ω : V) read d
    have ff : f ∈ height.val ^ (ω : V) :=
      functionGraphOver_function _ _ _ _ fun n hn => orbit.stages n hn
    obtain ⟨b,hb,cap⟩ := inaccessible_regular height big _ ωlow f ff
    obtain ⟨n,hn,high⟩ := orbit.cofinal b hb
    have tiny := cap _ (mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hn,rfl⟩))
    exact mem_irrefl b ((height.ordinal.of_mem hb).toIsTransitive.transitive _ tiny _ high)
  let index (i : V) (hi : i ∈ height.val) : Points height :=
    ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩
  let ord (i : V) (hi : i ∈ height.val) : Ordinal (Points height) :=
    ((TransitiveClass.ordinal_iff (P := U) (index i hi)).mpr (height.ordinal.of_mem hi)).toOrdinal
  have marked (c : V) (hc : c ∈ finalCuts W) : c ∈ height.val := by
    have d := domain_eq_of_mem_function fn
    have read := (cutSet_reads W (domain W) _ c).mp hc
    rcases read with inW | last
    · exact d ▸ inW.1
    · have nonzero : directFlag height.val height.val ≠ ∅ := by
        simpa only [d,sup] using last.2
      exact (notbig ((directFlag_ne_iff _ _).mp nonzero).2.2).elim
  refine ⟨sup,?_,?_⟩
  · intro i hi
    let a := ord i hi
    let len := a.succ
    obtain ⟨w,sw,dom,rows,h,graph,each⟩ := total len
    have cut : value (priorCutoffs W) i = (value (priorCutoffs w) a.val).val :=
      (outer_cut_agreement height seed.val fn atW sw len dom rows a.val a.lt_succ).1
    have width : value (priorWidths W) i = (value (priorWidths w) a.val).val :=
      outer_width_agreement height seed.val fn atW sw len dom rows a.val a.lt_succ
    have valid (t : Points height) (ht : t ∈ len.val) :
        IsOrdinal (value (priorCutoffs w) t) ∧ widthAt seed.val (priorCutoffs (w ↾ t)) t ∈ value (priorCutoffs w) t :=
      ⟨(each t ht).2.1.1.1,(each t ht).1 ▸ (each t ht).2.1.2.1⟩
    have grow := schedule_cutoffs_grow (seed := seed.val) len sw dom valid
    have bounds := widthAt_bounds_cutoffs (seed := seed.val) len a sw dom (le_of_lt a.lt_succ)
      (fun t ht => (valid t (a.lt_succ.le t ht)).1) (fun t ht => (grow t (a.lt_succ.le t ht)).2)
    rw [cut,width]
    refine ⟨rank_inaccessible_ascends height ωIn (each a.val a.lt_succ).2.1.1,
      (each a.val a.lt_succ).2.1.2.1,(grow a.val a.lt_succ).1,?_,?_⟩
    · intro t ht
      let b := index t (height.ordinal.toIsTransitive.transitive _ hi _ ht)
      have bl : b ∈ len.val := a.lt_succ.le b ht
      have eq : value (priorCutoffs W) t = (value (priorCutoffs w) b).val :=
        (outer_cut_agreement height seed.val fn atW sw len dom rows b bl).1
      rw [eq]
      exact (grow a.val a.lt_succ).2 b ht
    · intro t ht
      let b := index t (height.ordinal.toIsTransitive.transitive _ hi _ ht)
      have bl : b ∈ len.val := a.lt_succ.le b ht
      have eq : value (priorCutoffs W) t = (value (priorCutoffs w) b).val :=
        (outer_cut_agreement height seed.val fn atW sw len dom rows b bl).1
      rw [eq]
      apply (TransitiveClass.subset_iff (P := U) _ _).mp
      rw [(each a.val a.lt_succ).1]
      exact bounds b ht
  · intro c hc
    have cIn := marked c hc
    let a := ord c cIn
    let len := a.succ
    obtain ⟨w,sw,dom,rows,h,graph,each⟩ := total len
    have grow := schedule_cutoffs_grow (seed := seed.val) len sw dom
      (fun t ht => ⟨(each t ht).2.1.1.1,(each t ht).1 ▸ (each t ht).2.1.2.1⟩)
    have valid := finalCuts_inaccessible len a sw dom (le_of_lt a.lt_succ) (fun t ht => rows t (dom ▸ ht))
      ((outer_cut_agreement height seed.val fn atW sw len dom rows a.val a.lt_succ).2.mp hc)
      (fun t ht => (grow t (a.lt_succ.le t ht)).1) (fun t ht => (grow t (a.lt_succ.le t ht)).2)
    refine ⟨cIn,rank_inaccessible_ascends height ωIn valid.1,fun t ht => ?_⟩
    let b := index t (height.ordinal.toIsTransitive.transitive _ cIn _ ht)
    have bl : b ∈ len.val := a.lt_succ.le b ht
    have eq : value (priorCutoffs W) t = (value (priorCutoffs w) b).val :=
      (outer_cut_agreement height seed.val fn atW sw len dom rows b bl).1
    rw [eq]
    exact valid.2 b ht

/-- The exact successor-width rule and the rank bounds on labels
remain readable in the copied outer table. -/
theorem outer_capture_labels (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ωIn : (ω : V) ∈ cumulativeLevel height.val)
    (seed : Points height) (nat : (ω : Points height) ⊆ seed)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val), value W i = (scheduleRow seed ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    (valid : ∀ i ∈ height.val, Inaccessible (value (priorCutoffs W) i))
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value (priorCutoffs W) t ⊆ value (priorWidths W) i) :
    (∀ i ∈ height.val, value (priorCutoffs W) i ∈ height.val ∧ (ω : V) ⊆ value (priorWidths W) i) ∧
      ∀ i : Ordinal V, i.succ < height → i.succ.val ∉ finalCuts W ∧
        value (priorWidths W) i.succ.val = value (priorCutoffs W) i.val := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := MembershipEndEmbedding.rankInclusion height
  let index (x : V) (hx : x ∈ height.val) : Points height := ⟨x,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hx⟩
  let ord (x : V) (hx : x ∈ height.val) : Ordinal (Points height) :=
    ((TransitiveClass.ordinal_iff (P := U) (index x hx)).mpr (height.ordinal.of_mem hx)).toOrdinal
  constructor
  · intro x hx
    let i := ord x hx
    let len := i.succ
    obtain ⟨w,sw,dom,rows⟩ := woodin_schedule seed len
    have cut : value (priorCutoffs W) x = (value (priorCutoffs w) i.val).val :=
      (outer_cut_agreement height seed fn atW sw len dom rows i.val i.lt_succ).1
    have fits : value (priorCutoffs W) x ∈ cumulativeLevel height.val := cut.symm ▸ (value (priorCutoffs w) i.val).property
    refine ⟨(OpenTuring.SetTheory.Rank.ordinal_mem_level_iff (valid x hx).1.toOrdinal height).mp fits,?_⟩
    by_cases zero : x = ∅
    · obtain ⟨hist,_,read⟩ := woodin_history_of_rows len sw dom rows
      have h0 : i.val = ∅ := Subtype.ext (zero.trans e.map_empty.symm)
      have width : value (priorWidths w) i.val = seed :=
        (read i.val i.lt_succ).1.trans (by simp only [widthAt,ite_eq_left h0])
      have outer : value (priorWidths W) x = (value (priorWidths w) i.val).val :=
        outer_width_agreement height seed fn atW sw len dom rows i.val i.lt_succ
      have ωeq := TransitiveClass.omega_val (P := U) ωIn
      have mapped : (ω : Points height).val ⊆ seed.val := e.map_subset nat
      have lower : (ω : V) ⊆ seed.val := (congrArg (fun t : V => t ⊆ seed.val) ωeq).mp mapped
      exact (congrArg (fun t : V => (ω : V) ⊆ t) (outer.trans (congrArg Subtype.val width))).mpr lower
    · letI : IsOrdinal x := height.ordinal.of_mem hx
      have inside : (∅ : V) ∈ x := IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp zero)
      have first := valid ∅ (height.ordinal.toIsTransitive.transitive _ hx _ inside)
      exact subset_trans (first.1.toIsTransitive.transitive _ first.2.1) (later x hx ∅ inside)
  · intro i hi
    let a := ord i.val (i.lt_succ.trans hi)
    let len := a.succ.succ
    obtain ⟨w,sw,dom,rows⟩ := woodin_schedule seed len
    obtain ⟨hist,_,read⟩ := woodin_history_of_rows len sw dom rows
    have indexEq : a.succ.val.val = i.succ.val := e.map_succ a.val
    have no : a.succ.val ∉ finalCuts w := finalCuts_excludes_successor len sw dom (fun t ht => rows t (dom ▸ ht)) a
    have same := (outer_cut_agreement height seed fn atW sw len dom rows a.succ.val a.succ.lt_succ).2
    refine ⟨fun bad => no (same.mp ((congrArg (fun x : V => x ∈ finalCuts W) indexEq).mpr bad)),?_⟩
    have wEq := outer_width_agreement height seed fn atW sw len dom rows a.succ.val a.succ.lt_succ
    have kEq : value (priorCutoffs W) i.val = (value (priorCutoffs w) a.val).val :=
      (outer_cut_agreement height seed fn atW sw len dom rows a.val (a.lt_succ.trans a.succ.lt_succ)).1
    have innerEq := (read a.succ.val a.succ.lt_succ).1.trans
      ((widthAt_successor seed _ a).trans ((priorCutoffs_restriction sw dom (le_of_lt a.succ.lt_succ)).1 _ a.lt_succ))
    exact (congrArg (value (priorWidths W)) indexEq).symm.trans (wEq.trans ((congrArg Subtype.val innerEq).trans kEq.symm))

end OpenTuring.SetTheory.Forcing.Iteration
