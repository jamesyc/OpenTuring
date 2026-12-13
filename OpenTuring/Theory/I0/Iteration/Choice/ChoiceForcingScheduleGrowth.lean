module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WoodinHistory

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RankStage RankForcing

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every earlier cutoff is bounded by the current width when the earlier
cutoffs are strictly increasing. -/
theorem widthAt_bounds_cutoffs {seed w : V} (height i : Ordinal V) (seq : Seq w)
    (len : domain w = height.val) (fits : i ≤ height)
    (ordinal : ∀ k ∈ i.val, IsOrdinal (value (priorCutoffs w) k))
    (grows : ∀ t ∈ i.val, ∀ k ∈ t, value (priorCutoffs w) k ∈ value (priorCutoffs w) t) :
    ∀ k ∈ i.val, value (priorCutoffs w) k ⊆ widthAt seed (priorCutoffs (w ↾ i.val)) i.val := by
  classical
  let cut (k : V) := value (priorCutoffs w) k
  have prev := priorCutoffs_restriction seq len fits
  intro k hk
  have nz : i.val ≠ ∅ := fun eq => not_mem_empty (eq ▸ hk)
  by_cases successor : i.val = succ (⋃ˢ i.val)
  · have last : ⋃ˢ i.val ∈ i.val := (congrArg (fun t : V => ⋃ˢ i.val ∈ t) successor).mpr (mem_succ_self _)
    rw [widthAt,ite_eq_right nz,ite_eq_left successor,prev.1 _ last]
    rcases mem_succ_iff.mp ((congrArg (fun t : V => k ∈ t) successor).mp hk) with rfl | previous
    · exact subset_refl _
    · exact (ordinal _ last).toIsTransitive.transitive _ (grows _ last _ previous)
  · let sup := ⋃ˢ range (priorCutoffs (w ↾ i.val))
    have sub : cut k ⊆ sup := fun x hx => mem_sUnion_iff.mpr ⟨_,(prev.2 _).mpr ⟨k,hk,rfl⟩,hx⟩
    have os : IsOrdinal sup := IsOrdinal.sUnion fun v hv => by
      obtain ⟨t,ht,rfl⟩ := (prev.2 v).mp hv
      exact ordinal t ht
    rw [widthAt,ite_eq_right nz,ite_eq_right successor]
    split_ifs
    · exact sub
    · exact subset_trans sub ((successorCardinal_spec sup).1.toIsTransitive.transitive _ (ordinal_lt_successorCardinal os.toOrdinal))

/-- Valid rows in the Woodin schedule have strictly increasing
cutoffs; each cutoff is strictly larger than its index. -/
theorem schedule_cutoffs_grow_below {seed w : V} (height b : Ordinal V) (seq : Seq w) (len : domain w = height.val) (fits : b ≤ height)
    (valid : ∀ i ∈ b.val, IsOrdinal (value (priorCutoffs w) i) ∧
      widthAt seed (priorCutoffs (w ↾ i)) i ∈ value (priorCutoffs w) i) :
    ∀ i ∈ b.val, i ∈ value (priorCutoffs w) i ∧
      ∀ k ∈ i, value (priorCutoffs w) k ∈ value (priorCutoffs w) i := by
  classical
  let cut (i : V) := value (priorCutoffs w) i
  let P (i : V) := i ∈ b.val → i ∈ cut i ∧ ∀ k ∈ i, cut k ∈ cut i
  have d : ℒₛₑₜ-predicate[V] P := by unfold P cut; definability
  have all : ∀ i : Ordinal V, P i.val := by
    apply transfinite_induction P d
    intro i before ih
    let ν := (valid i.val ih).1.toOrdinal
    let μ := (ν.ordinal.of_mem (valid i.val ih).2).toOrdinal
    have old {k : V} (hk : k ∈ i.val) := before (i.ordinal.of_mem hk).toOrdinal hk
      (b.ordinal.toIsTransitive.transitive _ ih _ hk)
    have bounded := widthAt_bounds_cutoffs (seed := seed) height i seq len
      (subset_trans (b.ordinal.toIsTransitive.transitive _ ih) fits)
      (fun k hk => (valid k (b.ordinal.toIsTransitive.transitive _ ih _ hk)).1)
      (fun _ hk => (old hk).2)
    have dom : i ≤ μ := fun k hk => bounded k hk _ (old hk).1
    have lt : μ < ν := (valid i.val ih).2
    exact ⟨lt_of_le_of_lt dom lt,fun k hk => lt_of_le_of_lt
      (show ((valid k (b.ordinal.toIsTransitive.transitive _ ih _ hk)).1).toOrdinal ≤ μ from bounded k hk) lt⟩
  intro i hi
  exact all (b.ordinal.of_mem hi).toOrdinal hi

theorem schedule_cutoffs_grow {seed w : V} (height : Ordinal V) (seq : Seq w) (len : domain w = height.val)
    (valid : ∀ i ∈ height.val, IsOrdinal (value (priorCutoffs w) i) ∧
      widthAt seed (priorCutoffs (w ↾ i)) i ∈ value (priorCutoffs w) i) :
    ∀ i ∈ height.val, i ∈ value (priorCutoffs w) i ∧
      ∀ k ∈ i, value (priorCutoffs w) k ∈ value (priorCutoffs w) i :=
  schedule_cutoffs_grow_below height height seq len le_rfl valid

/-- Closure below an inaccessible index makes the supremum of the
earlier cutoffs equal that index, so the canonical support is direct. -/
theorem direct_stage_of_cutoff_closure {seed w : V} (height κ : Ordinal V) (small : κ < height)
    (seq : Seq w) (len : domain w = height.val) (rows : ∀ i ∈ height.val, value w i = scheduleStep seed (w ↾ i))
    (valid : ∀ i ∈ height.val, IsOrdinal (value (priorCutoffs w) i) ∧
      widthAt seed (priorCutoffs (w ↾ i)) i ∈ value (priorCutoffs w) i)
    (bounded : ∀ i ∈ κ.val, value (priorCutoffs w) i ∈ κ.val) (big : Inaccessible κ.val)
    (limit : OpenTuring.SetTheory.Rank.SuccClosed κ) :
    ⋃ˢ range (priorCutoffs (w ↾ κ.val)) = κ.val ∧ κ.val ∈ finalCuts w := by
  let u := w ↾ κ.val
  have sub := height.ordinal.toIsTransitive.transitive κ.val small
  have validBefore := schedule_cutoffs_grow height seq len valid
  have earlier := (priorCutoffs_restriction seq len sub).2
  have sup : ⋃ˢ range (priorCutoffs u) = κ.val := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨c,hc,xc⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i,hi,rfl⟩ := (earlier c).mp hc
      exact κ.ordinal.toIsTransitive.transitive _ (bounded _ hi) _ xc
    · intro hx
      exact mem_sUnion_iff.mpr ⟨_,(earlier _).mpr ⟨x,hx,rfl⟩,(validBefore x (sub x hx)).1⟩
  have nz : κ.val ≠ ∅ := fun eq => not_mem_empty ((congrArg (fun t : V => (ω : V) ∈ t) eq).mp big.2.1)
  have ns : κ.val ≠ succ (⋃ˢ κ.val) := by
    intro eq
    let b := (IsOrdinal.sUnion (fun i hi => κ.ordinal.of_mem hi)).toOrdinal
    have low : b < κ := (congrArg (fun t : V => b.val ∈ t) eq).mpr (mem_succ_self _)
    exact mem_irrefl κ.val ((congrArg (fun t : V => t ∈ κ.val) eq).mpr (limit b low))
  have flag := (directFlag_ne_iff κ.val _).mpr (show DirectAt κ.val (⋃ˢ range (priorCutoffs u)) from ⟨nz,ns,sup.symm ▸ big⟩)
  have typed : w ∈ range w ^ height.val := len ▸ seq.1.mem_function w
  have dom := domain_eq_of_mem_function (ClosedChoice.restriction_fn typed sub)
  have fl : value (flags w) κ.val = directFlag κ.val (⋃ˢ range (priorCutoffs u)) := by
    rw [flags_at (len.symm ▸ small),rows _ small]
    simp only [scheduleStep,dom,stageRecord,kpair.π₂_kpair,u]
  exact ⟨sup,cutSet_reads _ _ _ _ |>.mpr (.inl ⟨len.symm ▸ small,fl.symm ▸ flag⟩)⟩

private theorem domain_small (θ : Ordinal V) {A : V} (small : A ∈ cumulativeLevel θ.val) :
    domain A ∈ cumulativeLevel θ.val := by
  obtain ⟨b,hb,cap⟩ := (mem_cumulativeLevel θ).mp small
  let β := (θ.ordinal.of_mem hb).toOrdinal
  refine (mem_cumulativeLevel θ).mpr ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨y,hit⟩ := mem_domain_iff.mp hx
  exact (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive β) (cap _ hit)).1

private theorem successor_poset_small (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ) {Q o A : V}
    (q : Q ∈ cumulativeLevel θ.val) (a : A ∈ cumulativeLevel θ.val) :
    successorPoset Q o A ∈ cumulativeLevel θ.val := by
  let raw := ⋃ˢ domain A
  have r : raw ∈ cumulativeLevel θ.val := RankGround.union_small θ ⟨_,domain_small θ a⟩
  have typed := product_in_limit θ closed (domain_small θ r) q
  obtain ⟨b,hb,rB⟩ := (mem_cumulativeLevel θ).mp r
  obtain ⟨c,hc,tB⟩ := (mem_cumulativeLevel θ).mp typed
  let β := (θ.ordinal.of_mem hb).toOrdinal
  let χ := (θ.ordinal.of_mem hc).toOrdinal
  have pool : nameEntries Q A ∈ cumulativeLevel θ.val := by
    refine (mem_cumulativeLevel θ).mpr ⟨(max β χ).val,(show max β χ < θ from max_lt_iff.mpr ⟨hb,hc⟩),fun x hx => ?_⟩
    rcases mem_union_iff.mp hx with hx | hx
    · exact cumulativeLevel_mono (le_max_left β χ) _ (rB _ hx)
    · exact cumulativeLevel_mono (le_max_right β χ) _ (tB _ hx)
  exact RankGround.subset_small θ (product_in_limit θ closed q (RankGround.power_small θ closed ⟨_,pool⟩))
    (successorPoset_subset Q o A)

theorem limit_poset_small (θ i : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (reg : RegularLength θ.val) (early : i < θ) {S cuts : V}
    (rows : ∀ k ∈ i.val, value S k ∈ cumulativeLevel θ.val) :
    limitPoset S cuts i.val ∈ cumulativeLevel θ.val := by
  let bounded (k b : V) := b ∈ θ.val ∧ value S k ⊆ cumulativeLevel b
  have defined : ℒₛₑₜ-relation[V] bounded := by
    have := cumulativeLevel_defined (V := V)
    unfold bounded
    definability
  obtain ⟨F,dF,choose⟩ := definable_ordinal_selector bounded defined
  have bounds (k : V) (hk : k ∈ i.val) : bounded k (F k) := by
    obtain ⟨b,hb,cap⟩ := (mem_cumulativeLevel θ).mp (rows k hk)
    exact ((choose k).resolve_right (fun no => no.1 ⟨b,θ.ordinal.of_mem hb,hb,cap⟩)).2.1
  let f := functionGraphOver i.val F dF
  have fn : f ∈ θ.val ^ i.val := functionGraphOver_function _ _ _ _ fun k hk => (bounds k hk).1
  obtain ⟨β,hβ,cap⟩ := reg _ early _ fn
  let b := (θ.ordinal.of_mem hβ).toOrdinal
  have names : namePool S i.val ⊆ cumulativeLevel β := by
    intro x hx
    obtain ⟨k,hk,inside⟩ := mem_namePool_iff.mp hx
    obtain ⟨p,edge⟩ := mem_range_iff.mp inside
    have low := cap _ (mem_range_of_kpair_mem ((functionGraphOver_apply i.val F dF k _).mpr ⟨hk,rfl⟩))
    have bound : value S k ⊆ cumulativeLevel β := subset_trans (bounds k hk).2
      (cumulativeLevel_mono (show (θ.ordinal.of_mem (bounds k hk).1).toOrdinal ≤ b from le_of_lt low))
    exact (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive b) (bound _ edge)).2
  have pool := RankGround.subset_small θ (OpenTuring.SetTheory.Rank.level_in_level θ hβ) names
  have graph := product_in_limit θ closed (OpenTuring.SetTheory.Rank.ordinal_subset_level θ _ early) pool
  apply RankGround.subset_small θ (RankGround.power_small θ closed ⟨_,graph⟩)
  exact fun p hp => mem_power_iff.mpr (subset_prod_of_mem_function (mem_limit.mp hp).function)

/-- The initial forcing fits in any inaccessible rank that strictly
bounds its index and earlier admissible cutoffs. -/
theorem History.initial_poset_small [Countable V] {cuts widths ranks : V} {height : Ordinal V}
    (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
    (i θ : Ordinal V) (fits : i ≤ height) (early : i < θ) (big : Inaccessible θ.val)
    (earlier : ∀ k ∈ i.val, IsOrdinal (value ranks k) ∧ value ranks k ∈ θ.val ∧
      value widths k ∈ value ranks k ∧ (∅ : V) ∈ value widths k) :
    limitPoset (posets h.graph) cuts i.val ∈ cumulativeLevel θ.val := by
  have reg := inaccessible_regular θ big
  have one : (1 : V) ∈ θ.val := big.1.toIsTransitive.transitive _ big.2.1 _ one_mem_ω
  have closed := regular_length_succ_closed θ one reg
  let S := posets h.graph
  let R := orders h.graph
  let P (a : V) := a ∈ i.val → value S a ∈ cumulativeLevel θ.val
  have d : ℒₛₑₜ-predicate[V] P := by
    have := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have all : ∀ a : Ordinal V, P a.val := by
    apply transfinite_induction P d
    intro a ih ha
    have before := i.ordinal.toIsTransitive.transitive _ ha
    have small := limit_poset_small θ a closed reg (lt_trans (show a < i from ha) early)
      (cuts := cuts) (S := S) fun k hk => ih (a.ordinal.of_mem hk).toOrdinal hk (before k hk)
    obtain ⟨ord,below,low,_⟩ := earlier a.val ha
    let δ := ord.toOrdinal
    let γ := (ord.of_mem low).toOrdinal
    have law := h.order_laws_below nonzero a ((le_of_lt (show a < i from ha)).trans fits) fun k hk =>
      (earlier k (before k hk)).2.2.2
    have name := rank_levy_name_small law.2.1 law.1 law.2.2.1 law.2.2.2 γ δ θ low below closed reg small
    change value S a.val ∈ cumulativeLevel θ.val
    rw [h.poset_at (fits _ ha)]
    simp only [stageAt,kpair.π₁_kpair]
    exact successor_poset_small θ closed small name
  exact limit_poset_small θ i closed reg early fun k hk => all (i.ordinal.of_mem hk).toOrdinal hk

/-- A valid schedule prefix has rank-small initial forcing at its own
next inaccessible cutoff. -/
theorem History.schedule_initial_poset_small [Countable V] {seed w : V} {length : Ordinal V}
    (seq : Seq w) (len : domain w = length.val)
    (rows : ∀ t ∈ length.val, value w t = scheduleStep seed (w ↾ t))
    (h : History (finalCuts w) (priorWidths w) (priorCutoffs w) length.val)
    (reads : ∀ t ∈ length.val, value (priorWidths w) t = widthAt seed (priorCutoffs (w ↾ t)) t)
    (i : Ordinal V) (fits : i < length)
    (valid : ∀ k ∈ i.succ.val, Inaccessible (value (priorCutoffs w) k) ∧
      value (priorWidths w) k ∈ value (priorCutoffs w) k)
    (positive : ∀ k ∈ i.val, (∅ : V) ∈ value (priorWidths w) k) :
    limitPoset (posets h.graph) (finalCuts w) i.val ∈ cumulativeLevel (value (priorCutoffs w) i.val) := by
  have iFit : i.succ ≤ length := fun k hk => by
    rcases mem_succ_iff.mp hk with rfl | hk
    · exact fits
    · exact length.ordinal.toIsTransitive.transitive _ fits _ hk
  have big := (valid i.val i.lt_succ).1
  let θ := big.1.toOrdinal
  have grows := schedule_cutoffs_grow_below (seed := seed) length i.succ seq len iFit
    (fun k hk => ⟨(valid k hk).1.1,(reads k (iFit k hk)) ▸ (valid k hk).2⟩) i.val i.lt_succ
  have nonzero := zero_not_finalCuts (seed := seed) (w := w) (fun t ht => rows t (len ▸ ht))
  exact h.initial_poset_small nonzero i θ (le_of_lt fits) grows.1 big fun k hk =>
    let good := valid k (i.lt_succ.le k hk)
    ⟨good.1.1,grows.2 k hk,good.2,positive k hk⟩

end OpenTuring.SetTheory.Forcing.Iteration
