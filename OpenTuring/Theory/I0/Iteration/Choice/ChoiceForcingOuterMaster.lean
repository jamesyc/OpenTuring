module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingMasterAction
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterCutValidity
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterCharts
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterRecursion

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.Theory.I0.Iteration RankGround OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

omit [Countable V] in
private theorem orbit_mono {height critical s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height critical s j) :
    (∀ n ∈ (ω : V), znth s n ∈ znth s (SetTheory.succ n)) ∧
      ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → znth s n ⊆ znth s m := by
  have rises : ∀ n ∈ (ω : V), znth s n ∈ znth s (SetTheory.succ n) := by
    apply naturalNumber_induction (fun n => znth s n ∈ znth s (SetTheory.succ n)) (by definability)
    · rw [← orbit.shift 0 zero_mem_ω,orbit.first]
      exact orbit.rises
    · intro n hn ih
      have moved := (elem.mem_iff _ _).mp ih
      rwa [orbit.shift n hn,orbit.shift _ (ω_succ_closed hn)] at moved
  refine ⟨rises,fun n hn m hm nm => ?_⟩
  have all : ∀ m ∈ (ω : V), ∀ t ∈ SetTheory.succ m, znth s t ⊆ znth s m := by
    apply naturalNumber_induction (fun m => ∀ t ∈ SetTheory.succ m, znth s t ⊆ znth s m) (by definability)
    · intro t ht
      rcases mem_succ_iff.mp ht with rfl | empty
      · exact subset_refl _
      · exact (not_mem_empty empty).elim
    · intro t ht prev q hq
      rcases mem_succ_iff.mp hq with rfl | before
      · exact subset_refl _
      · exact subset_trans (prev q before)
          ((orbit.heightOrdinal.of_mem (orbit.stages _ (ω_succ_closed ht))).toIsTransitive.transitive _ (rises t ht))
  letI : IsOrdinal n := IsOrdinal.nat hn
  letI : IsOrdinal m := IsOrdinal.nat hm
  exact all m hm n (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp nm))

set_option maxHeartbeats 1000000 in
/-- The master construction for the fixed outer schedule. Each short
chart is obtained from an actual earlier collapse. The guard at the
first orbit index is the canonical top thread. -/
theorem outer_master (height : Ordinal V) {critical s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val critical s j)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (initial : Points height) (initialSmall : initial.val ∈ cumulativeLevel critical)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow initial ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩).val)
    (fixed : j W = W) (inverse : height.val ∉ finalCuts W) (nonzero : (∅ : V) ∉ finalCuts W)
    (h : History (finalCuts W) (priorWidths W) (priorCutoffs W) height.val)
    (graphEq : h.graph = posets W) (positive : ∀ t ∈ height.val, (∅ : V) ∈ value (priorWidths W) t)
    (direct : ∀ n ∈ (ω : V), znth s n ∈ finalCuts W)
    (cutLarge : ∀ c ∈ finalCuts W, IsOrdinal c → c ⊆ height.val → Inaccessible c)
    (stage : ∀ i ∈ height.val, (ω : V) ⊆ value (priorWidths W) i ∧
      IsOrdinal (value (priorCutoffs W) i) ∧ value (priorWidths W) i ∈ value (priorCutoffs W) i)
    (bound : ∀ i ∈ height.val, ∀ k ∈ i, value (priorCutoffs W) k ⊆ value (priorWidths W) i)
    (supply : ∀ n ∈ (ω : V), ∀ a ∈ znth s n, ∃ i : Ordinal V, i.succ.val ∈ znth s n ∧
      a ∈ value (priorCutoffs W) i.val ∧ value (priorCutoffs W) i.val ∈ znth s n)
    (choice : ∀ i : Ordinal V, ∀ hi : i < height,
      let P := limitPoset (posets h.graph) (finalCuts W) i.val
      let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts W) i.val
      ∀ laws : OrderLaws P R (topThread i.val), ∀ G : GroundGeneric P (Refines R),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let f := check laws.2.1 G laws.1 (topThread i.val)
        RegularLength (f (value (priorWidths W) i.val)) ∧
          ∀ a ∈ f (value (priorWidths W) i.val), OrdinalChoice.HistoryChoice a) :
    let P := limitPoset (posets h.graph) (finalCuts W) height.val
    let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts W) height.val
    j P = P ∧ j R = R ∧ ∃ p ∈ P, ∀ G : GroundGeneric P (Refines R), G.holds p →
      ∀ q, G.holds q → G.holds (j q) := by
  let cuts := finalCuts W
  let S := posets h.graph
  let O := orders h.graph
  let P (a : V) := limitPoset S cuts a
  let R (a : V) := limitOrder S O cuts a
  let width := priorWidths W
  let ranks := priorCutoffs W
  have noEnd : domain W ∉ finalCuts W := (domain_eq_of_mem_function fn).symm ▸ inverse
  have action (a : V) : j (P a) = P (j a) ∧ j (R a) = R (j a) := by
    simpa only [P,R,S,O,cuts,graphEq] using outer_master_action elem fixed noEnd a
  have pFix : j (P height.val) = P height.val := (action _).1.trans (congrArg P orbit.fixedHeight)
  have rFix : j (R height.val) = R height.val := (action _).2.trans (congrArg R orbit.fixedHeight)
  have moves (a p : V) (hp : p ∈ P a) : j p ∈ P (j a) := (action a).1 ▸ (elem.mem_iff _ _).mp hp
  have orders (a p q : V) (pq : Refines (R a) p q) : Refines (R (j a)) (j p) (j q) := by
    have pair : j (⟨p,q⟩ₖ : V) = (⟨j p,j q⟩ₖ : V) := SetTheoryMap.preservesFunction elem kpair.defined ![p,q]
    have mapped : j (⟨p,q⟩ₖ : V) ∈ j (R a) := (elem.mem_iff _ _).mp pq
    rw [pair,(action a).2] at mapped
    exact mapped
  obtain ⟨graph,_,_,code⟩ := orbit.lowerGraph
  obtain ⟨rises,mono⟩ := orbit_mono elem orbit
  let C (n : V) (hn : n ∈ (ω : V)) := (height.ordinal.of_mem (orbit.stages n hn)).toOrdinal
  have small (n : V) (hn : n ∈ (ω : V)) (i : V) (hi : i ∈ znth s n) :
      value S i ∈ cumulativeLevel (znth s n) := by
    simpa only [S,graphEq] using
      (outer_columns_below_orbit height elem orbit initial initialSmall fn atW hn hi).1
  let κ := C 0 zero_mem_ω
  have κh : κ < height := orbit.stages 0 zero_mem_ω
  have first := h.order_laws_below nonzero κ κh.le fun t ht => positive t (κh.le t ht)
  have fixedFirst : κ.val ⊆ j κ.val := by
    have low : κ.val ∈ j κ.val := (orbit.shift 0 zero_mem_ω).symm ▸ rises 0 zero_mem_ω
    have ord := (SetTheoryMap.relation elem IsOrdinal.defined ![κ.val]).mp κ.ordinal
    exact ord.toIsTransitive.transitive _ low
  have activeFirst (q : V) (hq : q ∈ P κ.val) : ((j q) ↾ κ.val) = q :=
    first_direct_prefix elem κ (direct 0 zero_mem_ω) fixedFirst (small 0 zero_mem_ω) hq
      (fun z hz =>
        let hz' : z ∈ cumulativeLevel (znth s (0 : V)) := hz
        orbit.fixed z (orbit.first ▸ hz'))
  have reflects (n : V) (hn : n ∈ (ω : V)) : ∀ p ∈ P (znth s n), Refines (R (znth s n)) p p :=
    (h.order_laws_below nonzero (C n hn) (show C n hn ≤ height from (show C n hn < height from orbit.stages n hn).le)
      (fun k hk => positive k ((show C n hn < height from orbit.stages n hn).le k hk))).1
  have fullMoves (r : V) (hr : r ∈ P height.val) : j r ∈ P height.val := by
    rw [← pFix]
    exact (elem.mem_iff _ _).mp hr
  obtain ⟨p,pIn,raw⟩ := master_of_orbit_blocks (steps := S) (orders := O) (cuts := cuts) (widths := width)
    (ranks := ranks) (graph := graph) (orbit := s) (seed := topThread κ.val)
    height inverse elem orbit.stages orbit.cofinal mono orbit.shift
    (fun n hn q hq => by
      rw [← orbit.shift n hn]
      exact masterImage_reads elem (C n hn) height (show C n hn < height from orbit.stages n hn).le
        code (direct n hn) (small n hn) hq)
    first.2.2.1 activeFirst reflects fullMoves (by
      intro n hn
      dsimp only
      intro guard guardIn baseLower
      let a := C n hn
      let b := C (SetTheory.succ n) (ω_succ_closed hn)
      have ab : a ≤ b := mono n hn _ (ω_succ_closed hn) (fun t ht => mem_succ_iff.mpr (.inr ht))
      have bh : b < height := orbit.stages _ (ω_succ_closed hn)
      have ah : a < height := orbit.stages _ hn
      have widthOrd (i : V) (hi : i ∈ b.val) : IsOrdinal (value width i) :=
        (stage i (bh.le i hi)).2.1.of_mem (stage i (bh.le i hi)).2.2
      have aBig := orbit_inaccessible elem orbit n hn
      have oneIn : (1 : V) ∈ a.val := a.ordinal.toIsTransitive.transitive _ aBig.2.1 _ one_mem_ω
      have pos (i : V) (hi : i ∈ b.val) := positive i (bh.le i hi)
      have shift : j a.val = b.val := orbit.shift n hn
      obtain ⟨g,gIn,rfl,prefixEq,lower⟩ := h.master_block (κ := a) (b := b) (graph := graph)
        nonzero elem ab bh.le shift code (direct n hn) (small n hn) oneIn pos
        (fun c hc ord cb _ => cutLarge c hc ord (subset_trans cb bh.le))
        (fun p hp => by
          have got : j p ∈ P (j a.val) := moves a.val p hp
          rw [shift] at got
          exact got)
        (fun p _ q _ pq => by
          have got : Refines (R (j a.val)) (j p) (j q) := orders a.val p q pq
          rw [shift] at got
          exact got) guardIn baseLower
        (by
          dsimp only
          intro H _
          let law := h.order_laws_below nonzero a ah.le fun t ht => positive t (ah.le t ht)
          letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
          intro A hA pop
          obtain ⟨β,hβ,sub⟩ := (mem_cumulativeLevel a).mp hA
          obtain ⟨i,ia,large,small⟩ := supply n hn β hβ
          have ih : i < height := (lt_trans i.lt_succ (show i.succ < a from ia)).trans ah
          have data := stage i.val ih
          let δ := data.2.1.toOrdinal
          let γ := (δ.ordinal.of_mem data.2.2).toOrdinal
          have below : γ < a := a.ordinal.toIsTransitive.transitive _ small _ data.2.2
          have fit : i.succ ≤ a := (show i.succ < a from ia).le
          have noCut : i.succ.val ∉ cuts := by
            intro hc
            have big := cutLarge i.succ.val hc i.succ.ordinal (fit.trans ah.le)
            have one : (1 : V) ∈ i.succ.val := i.succ.ordinal.toIsTransitive.transitive _ big.2.1 _ one_mem_ω
            exact (lt_irrefl i.succ) (RankForcing.regular_length_succ_closed i.succ one (inaccessible_regular i.succ big) i i.lt_succ)
          have bounded : A ∈ cumulativeLevel δ.val := (mem_cumulativeLevel δ).mpr ⟨β,large,sub⟩
          let sourceLaw := h.order_laws_below nonzero i ih.le fun t ht => positive t (ih.le t ht)
          exact ⟨γ.val,below,h.ground_chart_after_collapse nonzero i a γ δ fit ah.le noCut
            (fun t ht => positive t (ah.le t ht)) rfl rfl data.1 bounded pop
            (fun J => (choice i ih sourceLaw J).1) H⟩
        ) widthOrd (by
          intro i ib ai
          dsimp only
          intro K α low
          let law := h.order_laws_below nonzero i (ib.le.trans bh.le) fun t ht => pos t (ib.le t ht)
          letI := generic_extension_zf law.2.1 K law.1 law.2.2.1 law.2.2.2
          let f := checkEmbedding law.2.1 K law.1 law.2.2.1 law.2.2.2
          have widthContains (t : V) (ht : t ∈ a.val) : t ∈ value width i.val := by
            obtain ⟨k,ka,part,_⟩ := supply n hn t ht
            exact bound i.val (bh.le i.val ib) k.val (ai _ ((show k.succ < a from ka).le _ k.lt_succ)) _ part
          obtain ⟨reg,dc⟩ := choice i (ib.trans bh) law K
          have index := (f.mem_iff _ _).mpr (widthContains α.val low)
          have zero : (0 : GenericExtension law.2.1 K law.1) ∈ f.toEmbedding (value width i.val) := by
            have chk : f.toEmbedding (∅ : V) ∈ f.toEmbedding (value width i.val) :=
              (f.mem_iff _ _).mpr (pos _ ib)
            rw [f.map_empty] at chk
            exact chk
          exact ⟨reg,zero,index,dc _ index⟩
        )
      exact ⟨gIn,prefixEq,lower⟩)
  exact ⟨pFix,rFix,p,pIn,fun G gp => generic_closed_under_master elem pFix rFix raw G gp⟩

/-- The least-cutoff table supplies every ground hypothesis of the
master construction. The remaining input concerns choice and
regularity in the outer generics of its individual prefixes. -/
theorem outer_master_from_prefix_choice (height : Ordinal V) {critical s : V} {j : V → V}
    (elem : Elementary (· ∈ ·) j) (orbit : ClassOrbit height.val critical s j) (seq : Seq s)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    [Nonempty (Points height)] [(Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (seed : Ordinal (Points height)) (nat : (ω : Points height) ⊆ seed.val)
    (seedRegular : RegularLength seed.val) (seedShort : ∀ t ∈ seed.val, OrdinalChoice.HistoryChoice t)
    (seedSmall : seed.val.val ∈ cumulativeLevel critical)
    {W : V} (fn : W ∈ cumulativeLevel height.val ^ height.val)
    (atW : ∀ (i : V) (hi : i ∈ height.val),
      value W i = (scheduleRow seed.val ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩).val)
    (fixed : j W = W)
    (short : ∀ i : Ordinal V, ∀ hi : i < height,
      let P := limitPoset (posets (posets W)) (finalCuts W) i.val
      let R := limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) i.val
      ∀ laws : OrderLaws P R (topThread i.val), ∀ G : GroundGeneric P (Refines R),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let f := check laws.2.1 G laws.1 (topThread i.val)
        ∀ a ∈ f (value (priorWidths W) i.val), OrdinalChoice.HistoryChoice a) :
    let P := limitPoset (posets (posets W)) (finalCuts W) height.val
    let R := limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) height.val
    j P = P ∧ j R = R ∧ ∃ p ∈ P, ∀ G : GroundGeneric P (Refines R), G.holds p →
      ∀ q, G.holds q → G.holds (j q) := by
  let U (z : V) := z ∈ cumulativeLevel height.val
  letI : TransitiveClass U := ⟨fun {_ _} hx hy => (OpenTuring.SetTheory.Rank.level_transitive height).transitive _ hx _ hy,by unfold U; definability⟩
  letI : Nonempty (Subtype U) := inferInstanceAs (Nonempty (Points height))
  letI : (Subtype U)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := inferInstanceAs ((Points height)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
  let e := MembershipEndEmbedding.rankInclusion height
  let idx (i : V) (hi : i ∈ height.val) : Points height := ⟨i,OpenTuring.SetTheory.Rank.ordinal_subset_level height i hi⟩
  let index (i : V) (hi : i ∈ height.val) : Ordinal (Points height) :=
    ((TransitiveClass.ordinal_iff (P := U) (idx i hi)).mpr (height.ordinal.of_mem hi)).toOrdinal
  obtain ⟨h,graphEq,status⟩ := outer_history height elem orbit seq closed seed nat seedRegular seedShort seedSmall fn atW
  have positive (i : V) (hi : i ∈ height.val) := (status i hi).2.1
  obtain ⟨_,cutoffs,cuts⟩ := outer_cutoff_validity height elem orbit seq closed seed nat seedRegular seedShort fn atW
  have inverse : height.val ∉ finalCuts W := fun hc => mem_irrefl _ (cuts _ hc).1
  have nonzero : (∅ : V) ∉ finalCuts W := fun hc => not_mem_empty (cuts _ hc).2.1.2.1
  have total := rank_schedule_total height elem orbit seq closed seed nat seedRegular seedShort
  have naturals (i : V) (hi : i ∈ height.val) : (ω : V) ⊆ value (priorWidths W) i := by
    let a := index i hi
    obtain ⟨w,sw,dom,rows,_,_,each⟩ := total a.succ
    have inner := schedule_width_ordinal_and_naturals a.succ a a.lt_succ sw dom seed.ordinal nat
      (fun t ht => (each t (a.lt_succ.le t ht)).2.1.1)
    have same : value (priorWidths W) i = e.toEmbedding (value (priorWidths w) a.val) :=
      outer_width_agreement height seed.val fn atW sw a.succ dom rows a.val a.lt_succ
    have low : (ω : Points height) ⊆ value (priorWidths w) a.val := (each _ a.lt_succ).1.symm ▸ inner.2
    rw [same,← e.map_omega]
    exact e.map_subset low
  have direct (n : V) (hn : n ∈ (ω : V)) : znth s n ∈ finalCuts W := by
    let a := index (znth s n) (orbit.stages n hn)
    obtain ⟨w,sw,dom,rows,_,_,each⟩ := total a.succ
    have valid (t : Points height) (ht : t ∈ a.succ.val) : IsOrdinal (value (priorCutoffs w) t) ∧
        widthAt seed.val (priorCutoffs (w ↾ t)) t ∈ value (priorCutoffs w) t :=
      ⟨(each t ht).2.1.1.1,(each t ht).1 ▸ (each t ht).2.1.2.1⟩
    have old := (orbit_direct_stages height elem orbit seed.val seedSmall a.succ a sw dom rows valid hn rfl a.lt_succ).2
    exact (outer_cut_agreement height seed.val fn atW sw a.succ dom rows a.val a.lt_succ).2.mpr old
  have supply (n : V) (hn : n ∈ (ω : V)) (a : V) (ha : a ∈ znth s n) :
      ∃ i : Ordinal V, i.succ.val ∈ znth s n ∧ a ∈ value (priorCutoffs W) i.val ∧ value (priorCutoffs W) i.val ∈ znth s n := by
    have large := (cuts _ (direct n hn)).2.1
    let i := (large.1.of_mem ha).toOrdinal
    let c := large.1.toOrdinal
    have one : (1 : V) ∈ c.val := c.ordinal.toIsTransitive.transitive _ large.2.1 _ one_mem_ω
    exact ⟨i,RankForcing.regular_length_succ_closed c one (inaccessible_regular c large) i ha,
      (cutoffs i.val (height.ordinal.toIsTransitive.transitive _ (orbit.stages n hn) _ ha)).2.2.1,
      (cuts _ (direct n hn)).2.2 _ ha⟩
  have short' : ∀ i : Ordinal V, ∀ hi : i < height,
      let P := limitPoset (posets h.graph) (finalCuts W) i.val
      let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts W) i.val
      ∀ laws : OrderLaws P R (topThread i.val), ∀ G : GroundGeneric P (Refines R),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let f := check laws.2.1 G laws.1 (topThread i.val)
        ∀ a ∈ f (value (priorWidths W) i.val), OrdinalChoice.HistoryChoice a := by
    intro i hi
    rw [graphEq]
    exact short i hi
  have ready : ∀ i : Ordinal V, ∀ hi : i < height,
      let P := limitPoset (posets h.graph) (finalCuts W) i.val
      let R := limitOrder (posets h.graph) (orders h.graph) (finalCuts W) i.val
      ∀ laws : OrderLaws P R (topThread i.val), ∀ G : GroundGeneric P (Refines R),
        letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
        let f := check laws.2.1 G laws.1 (topThread i.val)
        RegularLength (f (value (priorWidths W) i.val)) ∧
          ∀ a ∈ f (value (priorWidths W) i.val), OrdinalChoice.HistoryChoice a := by
    intro i hi
    dsimp only
    intro law G
    exact ⟨(forcesRegular_iff law _).mp (status i.val hi).2.2 G,short' i hi law G⟩
  have result := outer_master height elem orbit seed.val seedSmall fn atW fixed inverse nonzero h graphEq positive direct
    (fun c hc _ _ => (cuts c hc).2.1)
    (fun i hi => ⟨naturals i hi,(cutoffs i hi).1.1,(cutoffs i hi).2.1⟩)
    (fun i hi => (cutoffs i hi).2.2.2.2) supply ready
  rw [← graphEq]
  exact result

end OpenTuring.SetTheory.Forcing.Iteration
