module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularBounds
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.WoodinSchedule

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem field_function (F : V → V) (d : ℒₛₑₜ-function₁[V] F) (h : V) :
    let g := ClosedChoice.projectHistory F d h
    g ∈ range g ^ domain h := by
  let step := fun (t k : V) => F (value t k)
  have dd := ClosedChoice.coordinate_def F d
  apply parameterGraph_function step dd
  intro k hk
  exact mem_range_of_kpair_mem ((parameterGraph_apply step dd (domain h) h k _).mpr ⟨hk,rfl⟩)

private theorem field_at (F : V → V) (d : ℒₛₑₜ-function₁[V] F) {h i : V} (hi : i ∈ domain h) :
    value (ClosedChoice.projectHistory F d h) i = F (value h i) := by
  letI := IsFunction.of_mem (field_function F d h)
  exact value_of_entry ((parameterGraph_apply _ _ (domain h) h i _).mpr ⟨hi,rfl⟩)

theorem posets_function (h : V) : posets h ∈ range (posets h) ^ domain h :=
  field_function kpair.π₁ kpair.π₁.defined.to_definable h

private theorem left_dom (h : V) : domain (posets h) = domain h := domain_eq_of_mem_function (field_function kpair.π₁ kpair.π₁.defined.to_definable h)
private theorem right_dom (h : V) : domain (orders h) = domain h := domain_eq_of_mem_function (field_function kpair.π₂ kpair.π₂.defined.to_definable h)
theorem posets_at {h i : V} (hi : i ∈ domain h) : value (posets h) i = kpair.π₁ (value h i) := field_at kpair.π₁ kpair.π₁.defined.to_definable hi
private theorem right_at {h i : V} (hi : i ∈ domain h) : value (orders h) i = kpair.π₂ (value h i) := field_at kpair.π₂ kpair.π₂.defined.to_definable hi

theorem stage_columns_at {h i : V} (hi : i ∈ domain h) :
    value (posets (posets h)) i = kpair.π₁ (kpair.π₁ (value h i)) ∧
      value (orders (posets h)) i = kpair.π₂ (kpair.π₁ (value h i)) := by
  have inside := (left_dom h).symm ▸ hi
  exact ⟨(posets_at inside).trans (congrArg kpair.π₁ (posets_at hi)),(right_at inside).trans (congrArg kpair.π₂ (posets_at hi))⟩

theorem widths_at {f i : V} (hi : i ∈ domain f) :
    value (priorWidths f) i = kpair.π₁ (kpair.π₂ (kpair.π₂ (value f i))) := by
  simp only [priorWidths,posets_at (by simpa only [right_dom] using hi : i ∈ domain (orders (orders f))),
    right_at (by simpa only [right_dom] using hi : i ∈ domain (orders f)),right_at hi]

theorem ranks_at {f i : V} (hi : i ∈ domain f) :
    value (priorCutoffs f) i = kpair.π₁ (kpair.π₂ (value f i)) := by
  simp only [priorCutoffs,posets_at (by simpa only [right_dom] using hi : i ∈ domain (orders f)),right_at hi]

theorem flags_at {f i : V} (hi : i ∈ domain f) :
    value (flags f) i = kpair.π₂ (kpair.π₂ (kpair.π₂ (value f i))) := by
  simp only [flags,right_at (by simpa only [right_dom] using hi : i ∈ domain (orders (orders f))),
    right_at (by simpa only [right_dom] using hi : i ∈ domain (orders f)),right_at hi]

/-- Restricting the history does not alter any cutoff at an earlier
index. Its cutoff range consists exactly of those earlier cutoffs. -/
theorem priorCutoffs_restriction {w h i : V} (seq : Seq w) (len : domain w = h) (early : i ⊆ h) :
    (∀ k ∈ i, value (priorCutoffs (w ↾ i)) k = value (priorCutoffs w) k) ∧
    ∀ x : V, x ∈ range (priorCutoffs (w ↾ i)) ↔ ∃ k ∈ i, x = value (priorCutoffs w) k := by
  letI := seq.1
  have typed : w ∈ range w ^ h := len ▸ IsFunction.mem_function w
  let u := w ↾ i
  have du : domain u = i := domain_eq_of_mem_function (ClosedChoice.restriction_fn typed early)
  have agrees (k : V) (hk : k ∈ i) : value (priorCutoffs u) k = value (priorCutoffs w) k := by
    rw [ranks_at (du.symm ▸ hk),ranks_at (len.symm ▸ early k hk),ClosedChoice.restricted_value typed early hk]
  have raw := field_function kpair.π₁ kpair.π₁.defined.to_definable (orders u)
  change priorCutoffs u ∈ range (priorCutoffs u) ^ domain (orders u) at raw
  have table : priorCutoffs u ∈ range (priorCutoffs u) ^ i := by simpa only [right_dom,du] using raw
  letI := IsFunction.of_mem table
  refine ⟨agrees,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨k,hit⟩ := mem_range_iff.mp hx
    have ki := (mem_of_mem_functions table hit).1
    exact ⟨k,ki,(value_of_entry hit).symm.trans (agrees k ki)⟩
  · rintro ⟨k,hk,rfl⟩
    exact (agrees k hk) ▸ mem_range_of_kpair_mem (function_value_entry table hk)

/-- Direct-limit flags outside an initial segment cannot affect its order. -/
private theorem cut_congr {steps ords C D : V} (i : Ordinal V)
    (eq : ∀ t : Ordinal V, t ≤ i → (t.val ∈ C ↔ t.val ∈ D)) :
    limitPoset steps C i.val = limitPoset steps D i.val ∧ limitOrder steps ords C i.val = limitOrder steps ords D i.val := by
  have support (p : V) : Support C i.val p ↔ Support D i.val p := by
    exact ⟨fun h c hc ord ci => h c ((eq ord.toOrdinal ci).mpr hc) ord ci,
      fun h c hc ord ci => h c ((eq ord.toOrdinal ci).mp hc) ord ci⟩
  have pos : limitPoset steps C i.val = limitPoset steps D i.val := by
    apply mem_ext_iff.mpr
    intro p
    rw [mem_limit,mem_limit]
    exact ⟨fun h => ⟨h.fn,h.length,h.legal,(support p).mp h.support⟩,
      fun h => ⟨h.fn,h.length,h.legal,(support p).mpr h.support⟩⟩
  refine ⟨pos,mem_ext_iff.mpr fun e => ?_⟩
  rw [mem_limitOrder,mem_limitOrder,pos]

@[expose] noncomputable def finalCuts (h : V) : V := cutSet h (domain h) (directFlag (domain h) (⋃ˢ range (priorCutoffs h)))

/-- Identify the history built by the least-cutoff recursion with the
flat forcing history on the same index set, including the current cut
at a direct limit. Each cutoff is tested against this very order. -/
theorem woodin_history_of_rows {seed w : V} (height : Ordinal V) (seq : Seq w)
    (len : domain w = height.val) (law : ∀ i ∈ height.val, value w i = scheduleStep seed (w ↾ i)) :
    ∃ h : History (finalCuts w) (priorWidths w) (priorCutoffs w) height.val,
      h.graph = posets w ∧ ∀ i ∈ height.val,
        let cuts := finalCuts w
        let γ := value (priorWidths w) i
        γ = widthAt seed (priorCutoffs (w ↾ i)) i ∧
        value (priorCutoffs w) i = nextCutoff (limitPoset (posets h.graph) cuts i)
          (limitOrder (posets h.graph) (orders h.graph) cuts i) (topThread i) γ := by
  letI := seq.1
  have fn : w ∈ range w ^ height.val := len ▸ IsFunction.mem_function w
  let t := posets w
  let S := posets t
  let O := orders t
  let C := finalCuts w
  let width := priorWidths w
  let rank := priorCutoffs w
  have all (i : V) (hi : i ∈ height.val) :
      value t i = stageAt S O C i (value width i) (value rank i) ∧
      value width i = widthAt seed (priorCutoffs (w ↾ i)) i ∧
      value rank i = nextCutoff (limitPoset S C i) (limitOrder S O C i) (topThread i) (value width i) := by
    let a := (height.ordinal.of_mem hi).toOrdinal
    let sub := height.ordinal.toIsTransitive.transitive i hi
    let u := w ↾ i
    have du : domain u = i := domain_eq_of_mem_function (ClosedChoice.restriction_fn fn sub)
    let b := widthAt seed (priorCutoffs u) i
    let flag := directFlag i (⋃ˢ range (priorCutoffs u))
    let D := cutSet u i flag
    let S' := posets (posets u)
    let O' := orders (posets u)
    let P := limitPoset S' D i
    let R := limitOrder S' O' D i
    let ν := nextCutoff P R (topThread i) b
    let stage := stageAt S' O' D i b ν
    have row : value w i = stageRecord stage ν b flag := by
      have prev : value w i = scheduleStep seed u := law i hi
      simpa only [scheduleStep,du] using prev
    have hw : i ∈ domain w := len.symm ▸ hi
    have μ : value width i = b := (widths_at hw).trans (by rw [row,stageRecord,kpair.π₂_kpair,kpair.π₂_kpair,kpair.π₁_kpair])
    have rk : value rank i = ν := (ranks_at hw).trans (by rw [row,stageRecord,kpair.π₂_kpair,kpair.π₁_kpair])
    have fl : value (flags w) i = flag := (flags_at hw).trans (by rw [row,stageRecord,kpair.π₂_kpair,kpair.π₂_kpair,kpair.π₂_kpair])
    have old {k : V} (hk : k ∈ i) : value u k = value w k := ClosedChoice.restricted_value fn sub hk
    have cs : ∀ c : Ordinal V, c ≤ a → (c.val ∈ D ↔ c.val ∈ C) := by
      intro c ca
      have ch : c < height := lt_of_le_of_lt ca (show a < height from hi)
      have diff : c.val ≠ domain w := fun e => ne_of_lt ch (Ordinal.ext (e.trans len))
      have full : c.val ∈ C ↔ value (flags w) c.val ≠ ∅ := by
        change c.val ∈ cutSet w (domain w) _ ↔ _
        rw [cutSet_reads]
        simp only [len.symm ▸ (show c.val ∈ height.val from ch),diff,true_and,false_and,or_false]
      rw [full,cutSet_reads]
      rcases eq_or_lt_of_le ca with eq | lt
      · have ci : c.val = i := congrArg Ordinal.val eq
        rw [ci,fl]
        simp
      · have early : c.val ∈ i := lt
        have nc : c.val ≠ i := fun e => mem_irrefl i (e ▸ early)
        simp only [early,nc,true_and,false_and,or_false]
        rw [flags_at (du.symm ▸ early),flags_at (len.symm ▸ ch),old early]
    have ps (k : V) (hk : k ∈ i) : value S' k = value S k := by
      have hu := du.symm ▸ hk
      have hw := len.symm ▸ sub k hk
      simp only [S',S,t,posets_at ((left_dom u).symm ▸ hu),posets_at hu,posets_at ((left_dom w).symm ▸ hw),posets_at hw,old hk]
    have os (k : V) (hk : k ∈ i) : value O' k = value O k := by
      have hu := du.symm ▸ hk
      have hw := len.symm ▸ sub k hk
      simp only [O',O,t,right_at ((left_dom u).symm ▸ hu),posets_at hu,right_at ((left_dom w).symm ▸ hw),posets_at hw,old hk]
    have ⟨pc,rc⟩ := cut_congr (steps := S) (ords := O) a cs
    have pEq : P = limitPoset S C i := (limitPoset_congr (cuts := D) ps).trans pc
    have rEq : R = limitOrder S O C i := (limitOrder_congr (cuts := D) ps os).trans rc
    refine ⟨(posets_at hw).trans ?_,μ,?_⟩
    · rw [row,stageRecord,kpair.π₁_kpair,μ,rk]
      change stageAt S' O' D i b ν = stageAt S O C i b ν
      exact congrArg₂ (fun Q o : V =>
        let A := rankLevyName Q o (topThread i) b ν
        (⟨successorPoset Q o A,successorOrder Q o A⟩ₖ : V)) pEq rEq
    · rw [μ,rk]
      exact congrArg₂ (fun x y => nextCutoff x y (topThread i) b) pEq rEq
  let stage : History C width rank height.val :=
    ⟨t,IsFunction.of_mem (field_function kpair.π₁ kpair.π₁.defined.to_definable w),(left_dom w).trans len,fun i hi => (all i hi).1⟩
  exact ⟨stage,rfl,fun i hi => (all i hi).2⟩

theorem zero_not_finalCuts {seed w : V} (rows : ∀ i ∈ domain w, value w i = scheduleStep seed (w ↾ i)) :
    (∅ : V) ∉ finalCuts w := by
  have flag (a : V) : directFlag ∅ a = ∅ := by
    by_contra h
    exact ((directFlag_ne_iff ∅ a).mp h).1 rfl
  rw [finalCuts,cutSet_reads]
  rintro (⟨inside,marked⟩ | ⟨last,marked⟩)
  · apply marked
    have empty : w ↾ (∅ : V) = ∅ :=
      mem_ext_iff.mpr fun z => ⟨fun hz => by
        obtain ⟨_,_,hi,_,_⟩ := mem_restrict_iff.mp hz
        exact (not_mem_empty hi).elim,fun hz => (not_mem_empty hz).elim⟩
    rw [flags_at inside,rows _ inside,empty]
    simp only [scheduleStep,domain_empty,stageRecord,kpair.π₂_kpair,flag]
  · exact marked (last ▸ flag _)

private theorem union_of_succ (i : Ordinal V) : ⋃ˢ i.succ.val = i.val := by
  apply mem_ext_iff.mpr
  intro x
  refine ⟨fun hx => ?_,fun hx => mem_sUnion_iff.mpr ⟨i.val,mem_succ_self i.val,hx⟩⟩
  obtain ⟨j,hj,xj⟩ := mem_sUnion_iff.mp hx
  rcases mem_succ_iff.mp hj with rfl | earlier
  · exact xj
  · exact i.ordinal.toIsTransitive.transitive j earlier x xj

theorem finalCuts_excludes_successor {seed w : V} (height : Ordinal V)
    (seq : Seq w) (len : domain w = height.val)
    (rows : ∀ k ∈ domain w, value w k = scheduleStep seed (w ↾ k))
    (i : Ordinal V) : i.succ.val ∉ finalCuts w := by
  have flag (sup : V) : directFlag i.succ.val sup = ∅ := by
    by_contra no
    apply ((directFlag_ne_iff _ _).mp no).2.1
    simpa only [union_of_succ] using (show i.succ.val = SetTheory.succ i.val from rfl)
  rw [finalCuts,cutSet_reads]
  rintro (⟨inside,marked⟩ | ⟨last,marked⟩)
  · have dom : domain (w ↾ i.succ.val) = i.succ.val := by
      letI := seq.1
      have fn : w ∈ range w ^ height.val := len ▸ IsFunction.mem_function w
      exact domain_eq_of_mem_function (ClosedChoice.restriction_fn fn
        (height.ordinal.toIsTransitive.transitive _ (len ▸ inside)))
    apply marked
    rw [flags_at inside,rows _ inside]
    simpa only [scheduleStep,dom,stageRecord,kpair.π₂_kpair] using flag (⋃ˢ range (priorCutoffs (w ↾ i.succ.val)))
  · exact marked (last ▸ flag _)

theorem widthAt_successor (seed previous : V) (i : Ordinal V) :
    widthAt seed previous i.succ.val = value previous i.val := by
  have member : i.val ∈ i.succ.val := mem_succ_self i.val
  have nonempty : i.succ.val ≠ ∅ := fun eq => not_mem_empty (eq ▸ member)
  have successor : i.succ.val = SetTheory.succ (⋃ˢ i.succ.val) := by
    simpa only [union_of_succ] using (show i.succ.val = SetTheory.succ i.val from rfl)
  rw [widthAt,ite_eq_right nonempty,ite_eq_left successor,union_of_succ]

/-- At a nonzero limit stage the earlier inaccessible cutoffs are
cofinal. An index may be chosen with its own successor still below the
limit, so the successor extension is available as an initial segment. -/
theorem schedule_limit_cutoff_supply {w : V} (height i : Ordinal V)
    (seq : Seq w) (len : domain w = height.val) (fits : i ≤ height)
    (nonzero : ⊥ < i) (limit : OpenTuring.SetTheory.Rank.SuccClosed i)
    (big : ∀ k ∈ i.val, Inaccessible (value (priorCutoffs w) k))
    (grows : ∀ t ∈ i.val, ∀ k ∈ t, value (priorCutoffs w) k ∈ value (priorCutoffs w) t) :
    ∃ γ : Ordinal V, γ.val = ⋃ˢ range (priorCutoffs (w ↾ i.val)) ∧ ⊥ < γ ∧
      ∀ a : Ordinal V, a < γ → ∃ k : Ordinal V, k.succ < i ∧
        a.val ∈ value (priorCutoffs w) k.val ∧ value (priorCutoffs w) k.val ∈ γ.val ∧
        value (priorCutoffs w) k.succ.val ∈ γ.val := by
  let sup := ⋃ˢ range (priorCutoffs (w ↾ i.val))
  have old := (priorCutoffs_restriction seq len fits).2
  have ord : IsOrdinal sup := IsOrdinal.sUnion (fun t ht => by
    obtain ⟨k,hk,rfl⟩ := (old t).mp ht
    exact (big k hk).1)
  let γ := ord.toOrdinal
  have zero : (0 : V) ∈ sup := mem_sUnion_iff.mpr ⟨_,(old _).mpr ⟨0,nonzero,rfl⟩,
    (big 0 nonzero).1.toIsTransitive.transitive _ (big 0 nonzero).2.1 _ empty_mem_ω⟩
  refine ⟨γ,rfl,zero,fun a ha => ?_⟩
  obtain ⟨t,ht,hit⟩ := mem_sUnion_iff.mp (show a.val ∈ sup from ha)
  obtain ⟨k,hk,rfl⟩ := (old t).mp ht
  let j := (i.ordinal.of_mem hk).toOrdinal
  have next : j.succ < i := limit j hk
  have after := limit j.succ next
  exact ⟨j,next,hit,mem_sUnion_iff.mpr ⟨_,(old _).mpr ⟨j.succ.val,next,rfl⟩,
    grows _ next _ (mem_succ_self k)⟩,
    mem_sUnion_iff.mpr ⟨_,(old _).mpr ⟨j.succ.succ.val,after,rfl⟩,grows _ after _ (mem_succ_self j.succ.val)⟩⟩

/-- A direct support cutoff equals the inaccessible supremum of its
earlier cutoff column. The column itself would violate regularity if
the direct index were strictly smaller. -/
theorem finalCuts_inaccessible {seed w : V} (height c : Ordinal V) (seq : Seq w)
    (len : domain w = height.val) (fits : c ≤ height)
    (rows : ∀ k ∈ domain w, value w k = scheduleStep seed (w ↾ k)) (marked : c.val ∈ finalCuts w)
    (covered : ∀ k ∈ c.val, k ∈ value (priorCutoffs w) k)
    (grows : ∀ t ∈ c.val, ∀ k ∈ t, value (priorCutoffs w) k ∈ value (priorCutoffs w) t) :
    Inaccessible c.val ∧ ∀ k ∈ c.val, value (priorCutoffs w) k ∈ c.val := by
  let previous := priorCutoffs (w ↾ c.val)
  let sup := ⋃ˢ range previous
  letI := seq.1
  have full : w ∈ range w ^ height.val := len ▸ IsFunction.mem_function w
  have dom : domain (w ↾ c.val) = c.val := domain_eq_of_mem_function (ClosedChoice.restriction_fn full fits)
  have direct : DirectAt c.val sup := by
    rw [finalCuts,cutSet_reads] at marked
    rcases marked with ⟨inside,flag⟩ | ⟨last,flag⟩
    · rw [flags_at inside,rows _ inside] at flag
      exact (directFlag_ne_iff _ _).mp (by simpa only [scheduleStep,dom,stageRecord,kpair.π₂_kpair] using flag)
    · have self : w ↾ c.val = w := IsFunction.restrict_eq_self w c.val
        (show domain w ⊆ c.val from last.symm ▸ subset_refl (domain w))
      apply (directFlag_ne_iff _ _).mp
      change directFlag c.val (⋃ˢ range (priorCutoffs (w ↾ c.val))) ≠ ∅
      rw [self,last]
      exact flag
  have limit : OpenTuring.SetTheory.Rank.SuccClosed c := by
    intro j jc
    have le : j.succ ≤ c := fun x hx => by
      rcases mem_succ_iff.mp hx with rfl | xj
      · exact jc
      · exact c.ordinal.toIsTransitive.transitive _ jc _ xj
    refine lt_of_le_of_ne le (fun eq => direct.2.1 ?_)
    simpa only [← eq,union_of_succ] using (show j.succ.val = SetTheory.succ j.val from rfl)
  let θ := direct.2.2.1.toOrdinal
  have old := (priorCutoffs_restriction seq len fits).2
  have raw : previous ∈ range previous ^ c.val := by
    have fn := field_function kpair.π₁ kpair.π₁.defined.to_definable (orders (w ↾ c.val))
    change previous ∈ range previous ^ domain (orders (w ↾ c.val)) at fn
    exact (right_dom _).trans dom ▸ fn
  have valid : previous ∈ sup ^ c.val := mem_function_of_mem_function_of_subset raw (fun t ht => by
    obtain ⟨k,hk,rfl⟩ := (old t).mp ht
    let j := (c.ordinal.of_mem hk).toOrdinal
    have next := limit j hk
    exact mem_sUnion_iff.mpr ⟨_,(old _).mpr ⟨j.succ.val,next,rfl⟩,grows _ next _ (mem_succ_self k)⟩)
  have lower : c ≤ θ := fun k hk => mem_sUnion_iff.mpr ⟨_,(old _).mpr ⟨k,hk,rfl⟩,covered k hk⟩
  have upper : θ ≤ c := le_of_not_gt (fun strict => by
    obtain ⟨b,hb,cap⟩ := inaccessible_regular θ direct.2.2 c.val strict previous valid
    obtain ⟨t,ht,bt⟩ := mem_sUnion_iff.mp (show b ∈ sup from hb)
    exact mem_irrefl b ((θ.ordinal.of_mem hb).toIsTransitive.transitive t (cap t ht) b bt))
  have eq : c.val = sup := congrArg Ordinal.val (le_antisymm lower upper)
  exact ⟨eq.symm ▸ direct.2.2,fun k hk => eq.symm ▸ range_subset_of_mem_function valid _
    ((old _).mpr ⟨k,hk,rfl⟩)⟩

end OpenTuring.SetTheory.Forcing.Iteration
