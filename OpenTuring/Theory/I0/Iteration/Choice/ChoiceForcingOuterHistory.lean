module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankCanonicalAgreement
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingScheduleStages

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
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open RankGround OpenTuring.SetTheory.RankStage RankForcing OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- The actual bounded rank-ground prefix underlying a canonical outer
row. The syntax and order match the outer prefix literally. -/
structure BoundedOuterPrefix (height : Ordinal V) [Nonempty (Points height)]
    [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (W k : V) where
  conditions : Points height
  order : Points height
  one : Points height
  width : Ordinal (Points height)
  cutoff : Ordinal (Points height)
  laws : OrderLaws conditions order one
  short : ForcesShort conditions order one width.val
  conditions_eq : conditions.val = limitPoset (posets (posets W)) (finalCuts W) k
  order_eq : order.val = limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) k
  one_eq : one.val = topThread k
  width_eq : width.val.val = value (priorWidths W) k
  cutoff_eq : cutoff.val.val = value (priorCutoffs W) k
  supply : ∀ b ∈ height.val, ∃ μ : Ordinal V, b ∈ μ.val ∧ μ < height ∧
    OpenTuring.SetTheory.Rank.SuccClosed μ ∧ RegularLength μ.val ∧ conditions.val ∈ cumulativeLevel μ.val

/-- The single outer table is an actual History over the outer universe.
Every row uses precisely the same canonical name as its rank-ground
calculation. Widths remain positive on the entire outer domain. -/
theorem outer_history_with_prefixes (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val)
    (seedRegular : RegularLength seed.val) (seedShort : ∀ t ∈ seed.val, HistoryChoice t)
    (seedIn : seed.val.val ∈ cumulativeLevel κ)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val) :
    ∃ h : History (finalCuts W) (priorWidths W) (priorCutoffs W) height.val,
      h.graph = posets W ∧ ∀ k ∈ height.val,
        IsOrdinal (value (priorWidths W) k) ∧ (∅ : V) ∈ value (priorWidths W) k ∧
        ForcesRegular (limitPoset (posets h.graph) (finalCuts W) k)
          (limitOrder (posets h.graph) (orders h.graph) (finalCuts W) k) (topThread k)
          (value (priorWidths W) k) ∧ Nonempty (BoundedOuterPrefix height W k) := by
  let U (x : V) := x ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := MembershipEndEmbedding.rankInclusion height
  let C := finalCuts W
  let S := posets (posets W)
  let O := orders (posets W)
  have domW := domain_eq_of_mem_function fn
  have pFn : posets W ∈ range (posets W) ^ height.val := domW ▸ posets_function W
  have stage (k : V) (hk : k ∈ height.val) :
      value (posets W) k = stageAt S O C k (value (priorWidths W) k) (value (priorCutoffs W) k) ∧
        IsOrdinal (value (priorWidths W) k) ∧ (∅ : V) ∈ value (priorWidths W) k ∧
        ForcesRegular (limitPoset S C k) (limitOrder S O C k) (topThread k) (value (priorWidths W) k) ∧
          Nonempty (BoundedOuterPrefix height W k) := by
    let pt : Points height := ⟨k,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hk⟩
    let i := ((TransitiveClass.ordinal_iff (P := U) pt).mpr (height.ordinal.of_mem hk)).toOrdinal
    let len := i.succ
    obtain ⟨w,sw,dom,rows,h,graph,valid⟩ := rank_schedule_total height elem orbit seq closed seed nat seedRegular seedShort len
    have widthRead (t : Points height) (ht : t ∈ len.val) :
        value (priorWidths w) t = widthAt seed.val (priorCutoffs (w ↾ t)) t := (valid t ht).1
    have naturals (t : Ordinal (Points height)) (ht : t < len) :
        (ω : Points height) ⊆ value (priorWidths w) t.val := by
      rw [widthRead _ ht]
      exact (schedule_width_ordinal_and_naturals len t ht sw dom seed.ordinal nat fun u hu =>
        (valid u (len.ordinal.toIsTransitive.transitive _ ht _ hu)).2.1.1).2
    have positive (t : Points height) (ht : t ∈ i.val) : (∅ : Points height) ∈ value (priorWidths w) t :=
      (naturals (i.ordinal.of_mem ht).toOrdinal (i.succ.ordinal.toIsTransitive.transitive _ i.lt_succ _ ht)) _ empty_mem_ω
    have nc := zero_not_finalCuts (seed := seed.val) (w := w) fun t ht => rows t (dom ▸ ht)
    have laws := h.order_laws_below nc i (le_of_lt i.lt_succ) positive
    let K := (height.ordinal.of_mem hk).toOrdinal
    obtain ⟨n,hn,kn⟩ := orbit.cofinal K.val hk
    have inaccessible := orbit_inaccessible elem orbit n hn
    let μ := inaccessible.1.toOrdinal
    have reg := inaccessible_regular μ inaccessible
    have one : (1 : V) ∈ μ.val := inaccessible.1.toIsTransitive.transitive _ inaccessible.2.1 _ one_mem_ω
    have μclosed := regular_length_succ_closed μ one reg
    have qSmall : limitPoset S C k ∈ cumulativeLevel μ.val :=
      limit_poset_small μ K μclosed reg kn fun t ht =>
        (outer_columns_below_orbit height elem orbit seed.val seedIn fn atW hn
          (μ.ordinal.toIsTransitive.transitive _ kn _ ht)).1
    have qInside : limitPoset S C k ∈ cumulativeLevel height.val :=
      cumulativeLevel_mono (le_of_lt (show μ < height from orbit.stages n hn)) _ qSmall
    obtain ⟨pEq,oEq,oneEq,γEq,δEq⟩ := outer_prefix_agreement height seed.val fn atW sw len dom rows i i.lt_succ
      (fun p hp => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ qInside _ hp)
    let Q := limitPoset (posets (posets w)) (finalCuts w) i.val
    let o := limitOrder (posets (posets w)) (orders (posets w)) (finalCuts w) i.val
    let γ := value (priorWidths w) i.val
    let δ := (valid i.val i.lt_succ).2.1.1.1.toOrdinal
    let A := rankLevyName Q o (topThread i.val) γ δ.val
    have early : OrderLaws Q o (topThread i.val) := by
      rw [graph] at laws
      exact laws
    have qEq : Q.val = limitPoset S C k := pEq
    have rEq : o.val = limitOrder S O C k := oEq
    have supply (b : V) (bh : b ∈ height.val) : ∃ ν : Ordinal V, b ∈ ν.val ∧ ν < height ∧
        OpenTuring.SetTheory.Rank.SuccClosed ν ∧ RegularLength ν.val ∧ Q.val ∈ cumulativeLevel ν.val := by
      let b' := (height.ordinal.of_mem bh).toOrdinal
      let bound := max b' μ
      have low : bound < height := max_lt_iff.mpr ⟨bh,orbit.stages n hn⟩
      obtain ⟨m,hm,advance⟩ := orbit.cofinal bound.val low
      have bn := orbit_inaccessible elem orbit m hm
      let ν := bn.1.toOrdinal
      have nr := inaccessible_regular ν bn
      have one : (1 : V) ∈ ν.val := bn.1.toIsTransitive.transitive _ bn.2.1 _ one_mem_ω
      refine ⟨ν,lt_of_le_of_lt (le_max_left b' μ) (show bound < ν from advance),orbit.stages m hm,
        regular_length_succ_closed ν one nr,nr,?_⟩
      rw [qEq]
      exact cumulativeLevel_mono (le_of_lt (lt_of_le_of_lt (le_max_right b' μ) (show bound < ν from advance))) _ qSmall
    have named : A.val = rankLevyName (limitPoset S C k) (limitOrder S O C k) (topThread k)
        (value (priorWidths W) k) (value (priorCutoffs W) k) := by
      have eq := rank_canonical_levy_agreement height early supply γ δ
      have p : (topThread i.val).val = topThread k := oneEq
      have wEq : value (priorWidths W) k = γ.val := γEq
      have dEq : value (priorCutoffs W) k = δ.val.val := δEq
      rw [qEq,rEq] at eq
      rw [wEq,dEq]
      exact eq.trans (congrArg (fun top : V =>
        rankLevyName (limitPoset S C k) (limitOrder S O C k) top γ.val δ.val.val) p)
    obtain ⟨ps,os⟩ := rank_successor_agreement height early A
    have cols := outer_successor_columns_agreement height seed.val fn atW sw len dom rows i.val i.lt_succ
    have po := h.poset_at i.lt_succ
    have oo := h.order_at i.lt_succ
    rw [graph] at po oo
    have p : value S k = successorPoset (limitPoset S C k) (limitOrder S O C k)
        (rankLevyName (limitPoset S C k) (limitOrder S O C k) (topThread k)
          (value (priorWidths W) k) (value (priorCutoffs W) k)) := by
      simp only [stageAt,kpair.π₁_kpair] at po
      have eq : value (posets (posets w)) i.val = successorPoset Q o A := po
      have raw := cols.1.symm.trans ((congrArg Subtype.val eq).trans ps)
      rw [qEq,rEq,named] at raw
      exact raw
    have o' : value O k = successorOrder (limitPoset S C k) (limitOrder S O C k)
        (rankLevyName (limitPoset S C k) (limitOrder S O C k) (topThread k)
          (value (priorWidths W) k) (value (priorCutoffs W) k)) := by
      simp only [stageAt,kpair.π₂_kpair] at oo
      have eq : value (orders (posets w)) i.val = successorOrder Q o A := oo
      have raw := cols.2.symm.trans ((congrArg Subtype.val eq).trans os)
      rw [qEq,rEq,named] at raw
      exact raw
    have pair : value (posets W) k = (⟨value S k,value O k⟩ₖ : V) := by
      obtain ⟨P₀,O₀,ν,μ',flag,r⟩ := scheduleRow_record seed.val i
      have read := (atW k hk).trans (congrArg Subtype.val r)
      have domK := domW.symm ▸ hk
      rw [posets_at domK,(stage_columns_at domK).1,(stage_columns_at domK).2,read]
      let z := e.toEmbedding (stageRecord (⟨P₀,O₀⟩ₖ : Points height) ν μ' flag)
      change kpair.π₁ z = (⟨kpair.π₁ (kpair.π₁ z),kpair.π₂ (kpair.π₁ z)⟩ₖ : V)
      simp only [z,stageRecord,e.map_kpair,kpair.π₁_kpair,kpair.π₂_kpair]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [pair,p,o']; rfl
    · have inner : IsOrdinal γ := (valid i.val i.lt_succ).2.1.1.1.of_mem (valid i.val i.lt_succ).2.1.2.1
      exact γEq.symm ▸ e.map_ordinal γ inner
    · have mapped := (e.mem_iff (∅ : Points height) γ).mpr ((naturals i i.lt_succ) _ empty_mem_ω)
      rw [e.map_empty] at mapped
      exact γEq.symm ▸ mapped
    · have innReg : ForcesRegular Q o (topThread i.val) γ := by
        have actual := (valid i.val i.lt_succ).2.2.2
        rw [graph] at actual
        exact actual
      let outer := e.map_order_laws early
      have outReg := (forcesRegular_iff outer γ.val).mpr fun K =>
        early_generic_width_regular height early K supply γ
          ((forcesRegular_iff early γ).mp innReg (e.restrictGeneric K))
      change ForcesRegular Q.val o.val (topThread i.val).val γ.val at outReg
      rw [qEq,rEq] at outReg
      have changeLabels := congrArg₂ (fun top width : V =>
        ForcesRegular (limitPoset S C k) (limitOrder S O C k) top width) oneEq γEq.symm
      exact changeLabels.mp outReg
    · have inner : IsOrdinal γ := (valid i.val i.lt_succ).2.1.1.1.of_mem (valid i.val i.lt_succ).2.1.2.1
      have innShort : ForcesShort Q o (topThread i.val) γ := by
        have actual := (valid i.val i.lt_succ).2.2.1
        rw [graph] at actual
        exact actual
      exact ⟨⟨Q,o,topThread i.val,inner.toOrdinal,δ,early,innShort,qEq,rEq,oneEq,γEq.symm,δEq.symm,supply⟩⟩
  exact ⟨⟨posets W,IsFunction.of_mem pFn,domain_eq_of_mem_function pFn,fun k hk => (stage k hk).1⟩,
    rfl,fun k hk => (stage k hk).2⟩

/-- The single outer table is an actual History over the outer universe.
Every row uses precisely the same canonical name as its rank-ground
calculation. Widths remain positive on the entire outer domain. -/
theorem outer_history (height : Ordinal V) {κ s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val κ s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val)
    (seedRegular : RegularLength seed.val) (seedShort : ∀ t ∈ seed.val, HistoryChoice t)
    (seedIn : seed.val.val ∈ cumulativeLevel κ)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height _ hi⟩).val) :
    ∃ h : History (finalCuts W) (priorWidths W) (priorCutoffs W) height.val,
      h.graph = posets W ∧ ∀ k ∈ height.val,
        IsOrdinal (value (priorWidths W) k) ∧ (∅ : V) ∈ value (priorWidths W) k ∧
        ForcesRegular (limitPoset (posets h.graph) (finalCuts W) k)
          (limitOrder (posets h.graph) (orders h.graph) (finalCuts W) k) (topThread k)
          (value (priorWidths W) k) := by
  obtain ⟨h,eq,rows⟩ := outer_history_with_prefixes height elem orbit seq closed seed nat seedRegular seedShort seedIn fn atW
  exact ⟨h,eq,fun k hk => ⟨(rows k hk).1,(rows k hk).2.1,(rows k hk).2.2.1⟩⟩

end OpenTuring.SetTheory.Forcing.Iteration
