module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterCutValidity

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage RankForcing OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

section Tail
variable {cuts widths ranks : V} {height : Ordinal V} (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

/-- A short choice principle verified in the outer prefix survives the
whole inverse limit. Later width bounds and direct cuts give the actual
closed quotient over that prefix. -/
theorem History.full_tail_for_short (nonzero : (∅ : V) ∉ cuts)
    (ord : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (positive : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
    (regular : ∀ i ∈ height.val, ForcesRegular (P[i]) (R[i]) (topThread i) (value widths i))
    (short : ∀ i ∈ height.val, ForcesShort (P[i]) (R[i]) (topThread i) (value widths i))
    (valid : ∀ i ∈ height.val, Inaccessible (value ranks i) ∧ value widths i ∈ value ranks i)
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value ranks t ⊆ value widths i)
    (direct : ∀ c ∈ cuts, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value ranks t ∈ c)
    (a γ : Ordinal V) (ha : a < height) (low : γ.val ∈ value widths a.val)
    (full : OrderLaws (P[height.val]) (R[height.val]) (topThread height.val))
    (G : GroundGeneric (P[height.val]) (Refines (R[height.val]))) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    ∃ (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val)) (H : GroundGeneric (P[a.val]) (Refines (R[a.val]))),
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let j := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
      (∀ q, H.holds q ↔ q ∈ P[a.val] ∧ ∃ p, G.holds p ∧ Refines (R[a.val]) (p ↾ a.val) q) ∧
      HistoryChoice (j.toEmbedding γ.val) ∧
      ∃ Q o one : GenericExtension base.2.1 H base.1, ∃ law : OrderLaws Q o one, ∃ K : GroundGeneric Q (Refines o),
        ∃ e : GenericExtension law.2.1 K law.1 ≃ GenericExtension full.2.1 G full.1,
          (∀ x y, x ∈ y ↔ e x ∈ e y) ∧ ClosedChoice.ClosedThrough Q o (j.map_ordinal γ.val γ.ordinal).toOrdinal ∧
          (∀ x : V, e (check law.2.1 K law.1 one (j.toEmbedding x)) = check full.2.1 G full.1 (topThread height.val) x) ∧
          ∃ F : GenericExtension full.2.1 G full.1,
            (∀ z, z ∈ F ↔ ∃ p, H.holds p ∧ z = check full.2.1 G full.1 (topThread height.val) p) ∧
            ∀ x : V, e (check law.2.1 K law.1 one ((genericNameModel base.2.1 H base.1).val x)) =
              nameValue F (check full.2.1 G full.1 (topThread height.val) x) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  have baseRank := valid a.val ha
  have belowRank : γ.val ∈ value ranks a.val :=
    baseRank.1.1.toIsTransitive.transitive _ baseRank.2 _ low
  have tailSmall (c : V) (hc : c ∈ cuts) (oc : IsOrdinal c) (_ : c ⊆ height.val) (ca : ¬ c ⊆ a.val) :
      Inaccessible c ∧ γ.val ∈ c ∧ P[a.val] ∈ cumulativeLevel c := by
    let d := oc.toOrdinal
    have ad : a < d := lt_of_not_ge ca
    obtain ⟨_,big,smallRanks⟩ := direct c hc
    refine ⟨big,oc.toIsTransitive.transitive _ (smallRanks a.val ad) _ belowRank,?_⟩
    exact h.initial_poset_small nonzero a d ha.le ad big fun k hk =>
      let kh := height.ordinal.toIsTransitive.transitive _ ha _ hk
      ⟨(valid k kh).1.1,smallRanks k (oc.toIsTransitive.transitive _ ad _ hk),(valid k kh).2,positive k kh⟩
  have widthBelow (i : Ordinal V) (hi : i < height) (ai : a ≤ i) : γ.val ∈ value widths i.val := by
    rcases eq_or_lt_of_le ai with rfl | lt
    · exact low
    exact later i.val hi a.val lt γ.val belowRank
  obtain ⟨base,H,projects,Q,order,one,laws,K,e,edges,closed,checks,F,filter,values⟩ :=
    h.closed_tail_factor_with_names nonzero ha.le le_rfl γ positive full G ord tailSmall (fun α le i hi ai => by
      let row := h.order_laws_below nonzero i hi.le fun k hk => positive k (hi.le k hk)
      try dsimp only
      intro J
      letI := generic_extension_zf row.2.1 J row.1 row.2.2.1 row.2.2.2
      let f := checkEmbedding row.2.1 J row.1 row.2.2.1 row.2.2.2
      let θ := (ord i.val hi).toOrdinal
      let w := (f.map_ordinal (value widths i.val) (ord i.val hi)).toOrdinal
      let t := (f.map_ordinal α.val α.ordinal).toOrdinal
      change AdmitsUnions w t
      have wt : t < w :=
        Ordinal.lt_def.mpr ((f.mem_iff _ _).mpr (Ordinal.lt_def.mp (lt_of_le_of_lt le (show γ < θ from widthBelow i hi ai))))
      have reg := (forcesRegular_iff row θ.val).mp (regular i.val hi) J
      have dc := (forcesShort_iff row.2.1 row.1 row.2.2.1 row.2.2.2 θ.val).mp (short i.val hi) J t.val
        (Ordinal.lt_def.mp wt)
      have empty := (f.mem_iff (∅ : V) θ.val).mpr (positive i.val hi)
      rw [f.map_empty] at empty
      refine ⟨reg,?_,wt,dc⟩
      rw [zero_def]
      change (∅ : GenericExtension row.2.1 J row.1) ∈ f.toEmbedding θ.val
      exact empty)
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let κ := (f.map_ordinal γ.val γ.ordinal).toOrdinal
  have dc : HistoryChoice κ.val := (forcesShort_iff base.2.1 base.1 base.2.2.1 base.2.2.2 (value widths a.val)).mp
    (short a.val ha) H κ.val ((f.mem_iff _ _).mpr low)
  exact ⟨base,H,projects,dc,Q,order,one,laws,K,e,edges,closed,checks,F,filter,values⟩

theorem History.full_short_choice (nonzero : (∅ : V) ∉ cuts)
    (ord : ∀ i ∈ height.val, IsOrdinal (value widths i))
    (positive : ∀ i ∈ height.val, (∅ : V) ∈ value widths i)
    (regular : ∀ i ∈ height.val, ForcesRegular (P[i]) (R[i]) (topThread i) (value widths i))
    (short : ∀ i ∈ height.val, ForcesShort (P[i]) (R[i]) (topThread i) (value widths i))
    (valid : ∀ i ∈ height.val, Inaccessible (value ranks i) ∧ value widths i ∈ value ranks i)
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value ranks t ⊆ value widths i)
    (direct : ∀ c ∈ cuts, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value ranks t ∈ c)
    (a γ : Ordinal V) (ha : a < height) (low : γ.val ∈ value widths a.val)
    (full : OrderLaws (P[height.val]) (R[height.val]) (topThread height.val))
    (G : GroundGeneric (P[height.val]) (Refines (R[height.val]))) :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    HistoryChoice (check full.2.1 G full.1 (topThread height.val) γ.val) := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  obtain ⟨base,H,_,dc,Q,order,one,laws,K,e,edges,closed,checks,_⟩ :=
    h.full_tail_for_short nonzero ord positive regular short valid later direct a γ ha low full G
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  let f := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let κ := (f.map_ordinal γ.val γ.ordinal).toOrdinal
  letI := generic_extension_zf laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2
  have moved := (history_choice_equiv e edges _).mp
    (closed_history_choice laws.2.1 K laws.1 laws.2.2.1 laws.2.2.2 κ dc closed)
  change HistoryChoice (e (check laws.2.1 K laws.1 one (f.toEmbedding γ.val))) at moved
  rw [checks γ.val] at moved
  exact moved

end Tail

/-- The verified outer schedule and outer prefix short choice yield
choice at the full checked height, using its checked critical clock. -/
theorem outer_inverse_limit_choice (height : Ordinal V) {critical sequence : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val critical sequence j)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    {W D : V} (fn : W ∈ D ^ height.val)
    (h : History (finalCuts W) (priorWidths W) (priorCutoffs W) height.val)
    (ord : ∀ i ∈ height.val, IsOrdinal (value (priorWidths W) i))
    (positive : ∀ i ∈ height.val, (∅ : V) ∈ value (priorWidths W) i)
    (sup : ⋃ˢ range (priorCutoffs W) = height.val)
    (valid : ∀ i ∈ height.val, Inaccessible (value (priorCutoffs W) i) ∧
      value (priorWidths W) i ∈ value (priorCutoffs W) i)
    (later : ∀ i ∈ height.val, ∀ t ∈ i, value (priorCutoffs W) t ⊆ value (priorWidths W) i)
    (direct : ∀ c ∈ finalCuts W, c ∈ height.val ∧ Inaccessible c ∧ ∀ t ∈ c, value (priorCutoffs W) t ∈ c) :
    let P := fun i => limitPoset (posets h.graph) (finalCuts W) i
    let R := fun i => limitOrder (posets h.graph) (orders h.graph) (finalCuts W) i
    (∀ i ∈ height.val, ForcesRegular (P i) (R i) (topThread i) (value (priorWidths W) i)) →
    (∀ i ∈ height.val, ForcesShort (P i) (R i) (topThread i) (value (priorWidths W) i)) →
    ∀ (full : OrderLaws (P height.val) (R height.val) (topThread height.val))
      (G : GroundGeneric (P height.val) (Refines (R height.val))),
      letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
      HistoryChoice (check full.2.1 G full.1 (topThread height.val) height.val) := by
  dsimp only
  intro regular short full G
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let e := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  let δ := (e.map_ordinal height.val height.ordinal).toOrdinal
  have nonzero : (∅ : V) ∉ finalCuts W := fun hz => not_mem_empty (direct ∅ hz).2.1.2.1
  letI := IsFunction.of_mem fn
  have len := domain_eq_of_mem_function fn
  have seq : Seq W := ⟨inferInstance,height.val,len,height.ordinal⟩
  have ranges := (priorCutoffs_restriction seq len (subset_refl height.val)).2
  have self : W ↾ height.val = W := IsFunction.restrict_eq_self W height.val (subset_of_eq len)
  rw [self] at ranges
  have all (α : Ordinal V) (ha : α < height) : HistoryChoice (e.toEmbedding α.val) := by
    obtain ⟨ν,hν,low⟩ := mem_sUnion_iff.mp (sup.symm ▸ (Ordinal.lt_def.mp ha))
    obtain ⟨t,ht,rfl⟩ := (ranges ν).mp hν
    let a := (height.ordinal.of_mem ht).toOrdinal
    have next := closed a ht
    exact h.full_short_choice nonzero ord positive regular short valid later direct a.succ α next
      (later a.succ.val next t a.lt_succ α.val low) full G
  have first := orbit_inaccessible elem orbit 0 zero_mem_ω
  have ωlow : (ω : V) ∈ height.val := height.ordinal.toIsTransitive.transitive _ (orbit.stages 0 zero_mem_ω) _ first.2.1
  let om := Ordinal.ω (V := V)
  let ω' := (e.map_ordinal om.val om.ordinal).toOrdinal
  let read (n : V) := znth sequence n
  have d : ℒₛₑₜ-function₁[V] read := by unfold read; definability
  let clock := functionGraphOver (ω : V) read d
  have cf : clock ∈ height.val ^ om.val :=
    functionGraphOver_function _ _ _ _ fun n hn => orbit.stages n hn
  letI : IsFunction (e.toEmbedding clock) := IsFunction.of_mem (e.map_function cf)
  have cofinal (a : GenericExtension full.2.1 G full.1) (ha : a ∈ δ.val) :
      ∃ n ∈ ω'.val, a ⊆ value (e.toEmbedding clock) n := by
    obtain ⟨i,hi,rfl⟩ := (e.mem_image_iff a height.val).mp ha
    obtain ⟨n,hn,high⟩ := orbit.cofinal i hi
    have entry : (⟨n,read n⟩ₖ : V) ∈ clock := (functionGraphOver_apply _ _ _ _ _).mpr ⟨hn,rfl⟩
    have same : value (e.toEmbedding clock) (e.toEmbedding n) = e.toEmbedding (read n) :=
      value_of_entry ((e.edge_iff clock n (read n)).mpr entry)
    refine ⟨e.toEmbedding n,(e.mem_iff _ _).mpr hn,?_⟩
    rw [same]
    exact (e.map_ordinal _ (height.ordinal.of_mem (orbit.stages n hn))).toIsTransitive.transitive
      _ ((e.mem_iff _ _).mpr high)
  change HistoryChoice δ.val
  intro Y
  apply choice_at_cofinal_height ω' δ (e.map_function cf) cofinal (all om ωlow)
  intro β hb
  obtain ⟨a,ha,eq⟩ := (e.mem_image_iff β.val height.val).mp (Ordinal.lt_def.mp hb)
  exact (congrArg (fun t => HistoryChoiceOn t Y) eq).mpr (all (height.ordinal.of_mem ha).toOrdinal ha Y)

end OpenTuring.SetTheory.Forcing.Iteration
