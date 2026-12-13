module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterHistory
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PrefixStage
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (OrdinalCover subset_retraction)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage RankForcing OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice InverseReflection
open OpenTuring.SetTheory.MembershipEndEmbedding OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- The bounded rank prefix supplies choice on all smaller generic
carriers. Inverse reflection promotes exactly this callback to the
successor carrier of the full-height prefix extension. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.bounded_prefix_carrier_choice
    {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    ∀ [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (schedule k : A) (row : BoundedOuterPrefix h schedule k),
      let inc := rankInclusion h
      let laws := inc.map_order_laws row.laws
      ∀ G : GroundGeneric (inc.toEmbedding row.conditions) (Refines (inc.toEmbedding row.order)),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let j := check laws.2.1 G laws.1 (inc.toEmbedding row.one)
        ∀ a ∈ row.width.val.val, HistoryChoiceOn (j a) (℘ (cumulativeLevel (j h.val))) := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  dsimp only
  intro _ _ schedule k row G
  let inc := rankInclusion h
  let laws := inc.map_order_laws row.laws
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := check laws.2.1 G laws.1 (inc.toEmbedding row.one)
  let e := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro i ih
    change (SetTheory.succ i.val).val ∈ height
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal ih
  have ambientDC := rank_constructible_pointed w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier dc
  let v : A := ⟨s,class_mem (base_in_class X) trace.1⟩
  obtain ⟨seq,len,orbit⟩ := class_orbit_of_trace w trace
  intro a ha
  let x : Points h := ⟨a,(OpenTuring.SetTheory.Rank.level_transitive h).transitive _ row.width.val.property _ ha⟩
  let b := (row.width.ordinal.of_mem (show x ∈ row.width.val from ha)).toOrdinal
  let γ := (inc.map_ordinal b.val b.ordinal).toOrdinal
  have γh : γ < h := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff γ h).mp x.property
  let H₀ := inc.restrictGeneric G
  letI := generic_extension_zf row.laws.2.1 H₀ row.laws.1 row.laws.2.2.1 row.laws.2.2.2
  let check₀ := checkEmbedding row.laws.2.1 H₀ row.laws.1 row.laws.2.2.1 row.laws.2.2.2
  have branch := (forcesShort_iff row.laws.2.1 row.laws.1 row.laws.2.2.1 row.laws.2.2.2 row.width.val).mp row.short H₀
    (check₀.toEmbedding b.val) ((check₀.mem_iff b.val row.width.val).mpr ha)
  have smaller := early_generic_carrier_choice h hclosed row.laws G row.supply b branch
  exact w.prefix_carrier_choice_from_reflection closed ambientDC v trace.1 orbit seq len γ γh
    row.conditions.val row.order.val row.one.val row.conditions.property row.order.property row.supply laws G
    (fun δ _ δh _ => by
      let d := (e.map_ordinal δ.val δ.ordinal).toOrdinal
      have fits : d < (e.map_ordinal h.val h.ordinal).toOrdinal := (e.mem_iff _ _).mpr δh
      exact smaller d fits)

omit [Countable V] in
/-- The checked ground carrier covers the sets of the prefix extension.
It is a subset of the new successor carrier. -/
private theorem prefix_choice_from_carrier {C : V} (height : Ordinal V)
    (rank : C = ℘ (cumulativeLevel height.val)) (live : IsNonempty C)
    (covers : ∀ Y : V, IsNonempty Y → OrdinalCover C Y)
    {P o one : V} (laws : OrderLaws P o one) (G : GroundGeneric P (Refines o)) :
    letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
    ∀ γ : Ordinal (GenericExtension laws.2.1 G laws.1),
      HistoryChoiceOn γ.val (℘ (cumulativeLevel (j.toEmbedding height.val))) → HistoryChoice γ.val := by
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  dsimp only
  intro γ choice
  have old : j.toEmbedding C ⊆ ℘ (cumulativeLevel (j.toEmbedding height.val)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff z C).mp hz
    have inside : x ∈ ℘ (cumulativeLevel height.val) := rank ▸ hx
    exact mem_power_iff.mpr (subset_trans (j.map_subset (mem_power_iff.mp inside)) (RankForcing.map_level_subset j height))
  obtain ⟨p,hp⟩ := live.nonempty
  have pop : IsNonempty (j.toEmbedding C) := ⟨_,(j.mem_iff _ _).mpr hp⟩
  obtain ⟨r,fn,onto⟩ := subset_retraction old pop
  exact history_choice_of_ordinal_covers γ pop (choice.of_surjection fn onto)
    (generic_carrier_covers laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2 covers)

/-- A canonical prefix forces short dependent choice over the full
constructible ground. The prefix forcing and its width are the bounded
row's literal outer coordinates. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.bounded_prefix_forces_short
    {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    ∀ [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (schedule k : A) (row : BoundedOuterPrefix h schedule k),
      ForcesShort row.conditions.val row.order.val row.one.val row.width.val.val := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  dsimp only
  intro _ _ schedule k row
  let laws := (rankInclusion h).map_order_laws row.laws
  apply (forcesShort_iff laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 row.width.val.val).mpr
  intro G
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let e := checkEmbedding laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff b row.width.val.val).mp hb
  let γ := (e.map_ordinal a (((rankInclusion h).map_ordinal row.width.val row.width.ordinal).of_mem ha)).toOrdinal
  have carrier := w.bounded_prefix_carrier_choice closed dc trace schedule k row G a ha
  have rank : basePoint X = ℘ (cumulativeLevel h.val) :=
    w.source_orbit_levels.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have chart := rank_carrier_presentation w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier
  exact prefix_choice_from_carrier h rank chart.populated chart.covers laws G γ carrier

/-- The canonical outer history together with actual short choice on
every full-height prefix of the constructible ground. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.outer_history_forces_short
    {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    let K : A := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    ∀ [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (seed : Ordinal (Points h)), (ω : Points h) ⊆ seed.val → RegularLength seed.val →
      (∀ t ∈ seed.val, HistoryChoice t) → seed.val.val ∈ cumulativeLevel K →
      ∀ {schedule : A}, schedule ∈ cumulativeLevel h.val ^ h.val →
      (∀ (i : A) (hi : i ∈ h.val), value schedule i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level h _ hi⟩).val) →
      ∃ table : History (finalCuts schedule) (priorWidths schedule) (priorCutoffs schedule) h.val,
        table.graph = posets schedule ∧ ∀ k ∈ h.val,
          IsOrdinal (value (priorWidths schedule) k) ∧ (∅ : A) ∈ value (priorWidths schedule) k ∧
          ForcesRegular (limitPoset (posets table.graph) (finalCuts schedule) k)
            (limitOrder (posets table.graph) (orders table.graph) (finalCuts schedule) k) (topThread k)
            (value (priorWidths schedule) k) ∧
          ForcesShort (limitPoset (posets table.graph) (finalCuts schedule) k)
            (limitOrder (posets table.graph) (orders table.graph) (finalCuts schedule) k) (topThread k)
            (value (priorWidths schedule) k) := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  dsimp only
  intro _ _ seed nat seedRegular seedShort seedIn schedule fn atW
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro i ih
    change (SetTheory.succ i.val).val ∈ height
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal ih
  obtain ⟨seq,_,orbit⟩ := class_orbit_of_trace w trace
  obtain ⟨table,graph,rows⟩ := outer_history_with_prefixes h w.classMap_elementary orbit seq hclosed
    seed nat seedRegular seedShort seedIn fn atW
  refine ⟨table,graph,fun k hk => ?_⟩
  obtain ⟨ord,positive,regular,⟨row⟩⟩ := rows k hk
  have short := w.bounded_prefix_forces_short closed dc trace schedule k row
  rw [row.conditions_eq,row.order_eq,row.one_eq,row.width_eq] at short
  exact ⟨ord,positive,regular,by simpa only [graph] using short⟩

end OpenTuring.SetTheory.Forcing.Iteration
