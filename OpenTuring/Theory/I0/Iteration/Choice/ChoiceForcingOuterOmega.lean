module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterCutValidity
public import OpenTuring.Theory.I0.Iteration.InverseReflection.OrbitShift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationDC

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration InverseReflection
open OpenTuring.SetTheory.MembershipEndEmbedding
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

omit [Countable V] in
/-- At stage zero the width is the seed. Every later width includes
the first inaccessible cutoff. -/
theorem outer_widths_above_omega (height : Ordinal V)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (strict : Ordinal.ω < seed)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val)
    (valid : ∀ i ∈ height.val, Inaccessible (value (priorCutoffs W) i))
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value (priorCutoffs W) t ⊆ value (priorWidths W) i) :
    ∀ i ∈ height.val, (ω : V) ∈ value (priorWidths W) i := by
  let e := rankInclusion height
  intro i hi
  by_cases zero : i = ∅
  · subst i
    let z : Ordinal (Points height) := ⊥
    obtain ⟨w,sw,dom,rows⟩ := woodin_schedule seed.val z.succ
    obtain ⟨_,_,read⟩ := woodin_history_of_rows z.succ sw dom rows
    have hz : z.val = ∅ := rfl
    have width : value (priorWidths w) z.val = seed.val :=
      (read z.val z.lt_succ).1.trans (by simp only [widthAt,ite_eq_left hz])
    have outer := outer_width_agreement height seed.val fn atW sw z.succ dom rows z.val z.lt_succ
    rw [width] at outer
    have empty : z.val.val = (∅ : V) := e.map_empty
    have mapped : e.toEmbedding (ω : Points height) ∈ e.toEmbedding seed.val :=
      (e.mem_iff _ _).mpr strict
    rw [e.map_omega] at mapped
    have atZero : value (priorWidths W) (∅ : V) = seed.val.val :=
      (congrArg (value (priorWidths W)) empty).symm.trans outer
    exact atZero.symm ▸ mapped
  · letI : IsOrdinal i := height.ordinal.of_mem hi
    have inside : (∅ : V) ∈ i := IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp zero)
    exact later i hi ∅ inside (ω : V)
      ((valid ∅ (height.ordinal.toIsTransitive.transitive _ hi _ inside)).2.1)

/-- The full iteration is ω-closed when every width is strictly above
ω and the marked direct cuts are inaccessible. -/
theorem History.full_omega_closed {height : Ordinal V} {W : V}
    (table : History (finalCuts W) (priorWidths W) (priorCutoffs W) height.val)
    (dc : HistoryChoice (ω : V))
    (ord : ∀ i ∈ height.val, IsOrdinal (value (priorWidths W) i))
    (pos : ∀ i ∈ height.val, (∅ : V) ∈ value (priorWidths W) i)
    (strict : ∀ i ∈ height.val, (ω : V) ∈ value (priorWidths W) i)
    (regular : ∀ i ∈ height.val, ForcesRegular
      (limitPoset (posets table.graph) (finalCuts W) i)
      (limitOrder (posets table.graph) (orders table.graph) (finalCuts W) i)
      (topThread i) (value (priorWidths W) i))
    (direct : ∀ c ∈ finalCuts W, Inaccessible c) :
    ClosedChoice.ClosedThrough
      (limitPoset (posets table.graph) (finalCuts W) height.val)
      (limitOrder (posets table.graph) (orders table.graph) (finalCuts W) height.val)
      (Ordinal.ω (V := V)) := by
  have nonzero : (∅ : V) ∉ finalCuts W := fun hc => not_mem_empty (direct ∅ hc).2.1
  refine table.closed_through nonzero pos (Ordinal.ω (V := V)) dc ord ?_ ?_ height le_rfl
  · intro c hc co _
    exact ⟨(direct c hc).2.1,inaccessible_regular co.toOrdinal (direct c hc)⟩
  · intro i hi
    dsimp only
    intro H _
    let law := table.order_laws nonzero pos i hi.le
    letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
    let j := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
    exact ⟨(forcesRegular_iff law _).mp (regular i.val hi) H,(j.mem_iff _ _).mpr (strict i.val hi)⟩

omit [Countable V] in
/-- The original class orbit is itself a ground-coded, cofinal
ω-sequence. Ordinary ground DC supplies history choice at ω. -/
theorem class_orbit_ground_clock {height κ W X U graph s : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) :
    letI := class_zf X
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    let v : A := ⟨s,class_mem (base_in_class X) trace.1⟩
    Ordinal.ω < h ∧ v ∈ h.val ^ (ω : A) ∧
      (∀ b ∈ h.val, ∃ n ∈ (ω : A), b ∈ value v n) ∧ HistoryChoice (ω : A) := by
  letI := class_zf X
  let A := ConstructiblePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  let v : A := ⟨s,class_mem (base_in_class X) trace.1⟩
  obtain ⟨seq,len,orbit⟩ := class_orbit_of_trace w trace
  letI := seq.1
  have dom : domain v = (ω : A) := seq.domain_eq.trans len
  have atV (n : A) (hn : n ∈ (ω : A)) : value v n = znth v n :=
    value_of_entry (seq.znth (len.symm ▸ hn))
  have typed : v ∈ h.val ^ (ω : A) := by
    refine dom ▸ mem_function_of_mem_function_of_subset (IsFunction.mem_function v) ?_
    intro x hx
    obtain ⟨n,entry⟩ := mem_range_iff.mp hx
    have hn : n ∈ (ω : A) := dom ▸ mem_domain_of_kpair_mem entry
    rw [← value_of_entry entry,atV n hn]
    exact orbit.stages n hn
  have d := rank_constructible_pointed w.heightOrdinal.toOrdinal closed w.naturals_below_height w.carrier dc
  exact ⟨(omega_below_critical w.classMap_elementary orbit.criticalOrdinal.toOrdinal orbit.rises orbit.fixed).trans orbit.below,
    typed,fun b hb => by
      obtain ⟨n,hn,hit⟩ := orbit.cofinal b hb
      exact ⟨n,hn,(atV n hn).symm ▸ hit⟩,
    omega_history_choice d⟩

end OpenTuring.SetTheory.Forcing.Iteration
