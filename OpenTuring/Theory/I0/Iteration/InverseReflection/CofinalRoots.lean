module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Prescriptions

public section

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.OmegaInterpretation (add add_mem_omega add_succ succ_add)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def profile (S h cuts n m : V) :=
  value (inversePrefix S (finiteTail h n) m) (znth cuts (add n m))

private theorem profile_definable (S h cuts : V) : ℒₛₑₜ-function₂[V] (profile S h cuts) := by
  have := finiteTail_definable h
  have := prefix_all_definable (V := V)
  unfold profile
  definability

/-- A prefix carries each bounded rank to the rank at the image
ordinal. This is an internal induction, even on nonstandard prefixes. -/
theorem prefix_rank_action {S maps h : V} (sys : CarrierSystem S maps) (ordIn : h ⊆ S)
    (rankIn : ∀ u ∈ h, cumulativeLevel u ∈ S)
    (into : ∀ i ∈ (ω : V), ∀ u ∈ h, value (znth maps i) u ∈ h)
    (action : ∀ i ∈ (ω : V), ∀ u ∈ h,
      value (znth maps i) (cumulativeLevel u) = cumulativeLevel (value (znth maps i) u)) :
    ∀ n ∈ (ω : V), ∀ u ∈ h,
      value (inversePrefix S maps n) u ∈ h ∧
      value (inversePrefix S maps n) (cumulativeLevel u) = cumulativeLevel (value (inversePrefix S maps n) u) := by
  let P (n : V) := ∀ u ∈ h,
    value (inversePrefix S maps n) u ∈ h ∧
    value (inversePrefix S maps n) (cumulativeLevel u) = cumulativeLevel (value (inversePrefix S maps n) u)
  have d : ℒₛₑₜ-predicate[V] P := by
    have := inversePrefix_definable S maps
    have := (cumulativeLevel_defines (V := V)).to_definable
    unfold P
    definability
  apply naturalNumber_induction P d
  · intro u hu
    have fixed {a : V} (ha : a ∈ S) : value (SetTheory.identity S) a = a :=
      value_of_entry (kpair_mem_identity_iff.mpr ⟨ha,rfl⟩)
    rw [inversePrefix_zero,fixed (ordIn u hu),fixed (rankIn u hu)]
    exact ⟨hu,rfl⟩
  · intro n hn ih u hu
    rw [prefix_apply sys hn (ordIn u hu),prefix_apply sys hn (rankIn u hu),action n hn u hu]
    exact ih _ (into n hn u hu)

/-- A tower of repeated roots still has cofinal ordinal images even
when their individual critical points no longer jump to a common κ.
Otherwise the suprema of the chopped tails strictly descend. -/
theorem cofinal_prefix_images {S h cuts : V} (height : Ordinal V) (ordIn : height.val ⊆ S)
    (sys : CarrierSystem S h) (small : ∀ n ∈ (ω : V), znth cuts n ∈ height.val)
    (bounded : ∀ n ∈ (ω : V), ∀ t ∈ height.val, value (znth h n) t ∈ height.val)
    (extensive : ∀ n ∈ (ω : V), ∀ t ∈ height.val, t ⊆ value (znth h n) t)
    (moves : ∀ n ∈ (ω : V), ∀ t ∈ height.val, znth cuts (SetTheory.succ n) ⊆ t → t ∈ value (znth h n) t)
    (continuous : ∀ n ∈ (ω : V), ∀ f ∈ height.val ^ (ω : V), ⋃ˢ range f ∈ height.val →
      ∀ y ∈ value (znth h n) (⋃ˢ range f), ∃ z ∈ range f, y ∈ value (znth h n) z) :
    ∀ a ∈ height.val, ∃ m ∈ (ω : V), a ∈ value (inversePrefix S (finiteTail h 0) m) (znth cuts m) := by
  let F := profile S h cuts
  have defF := profile_definable S h cuts
  let T := fun n : V => parameterGraph F defF (ω : V) n
  let limit := fun n : V => ⋃ˢ range (T n)
  have td : ℒₛₑₜ-function₁[V] T := by
    let _ := parameterGraph_definable F defF
    exact DefinableFunction₂.comp (F := parameterGraph F defF) (DefinableFunction.const (ω : V)) (DefinableFunction.projection 0)
  have ld : ℒₛₑₜ-function₁[V] limit := by unfold limit; definability
  have fBound (n m : V) (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) : F n m ∈ height.val := by
    let maps := finiteTail h n
    have system : CarrierSystem S maps := by
      constructor
      · intro i hi; rw [finiteTail_at _ _ hi]; exact sys.function _ (add_mem_omega n i hn hi)
      · intro i hi; rw [finiteTail_at _ _ hi]; exact sys.compares _ (add_mem_omega n i hn hi)
    let Q (t : V) := ∀ x ∈ height.val, value (inversePrefix S maps t) x ∈ height.val
    have d : ℒₛₑₜ-predicate[V] Q := by have := inversePrefix_definable S maps; unfold Q; definability
    have all : ∀ t ∈ (ω : V), Q t := by
      apply naturalNumber_induction Q d
      · intro x hx
        rw [inversePrefix_zero,show value (SetTheory.identity S) x = x from value_of_entry (kpair_mem_identity_iff.mpr ⟨ordIn _ hx,rfl⟩)]
        exact hx
      · intro t ht ih x hx
        rw [prefix_apply system ht (ordIn _ hx)]
        apply ih
        rw [finiteTail_at _ _ ht]
        exact bounded _ (add_mem_omega n t hn ht) _ hx
    exact all m hm _ (small _ (add_mem_omega n m hn hm))
  have fn (n : V) (hn : n ∈ (ω : V)) : T n ∈ height.val ^ (ω : V) :=
    parameterGraph_function _ _ _ _ _ (fun m hm => fBound n m hn hm)
  have vals (n m : V) (hm : m ∈ (ω : V)) : F n m ∈ range (T n) :=
    mem_range_of_kpair_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨hm,rfl⟩)
  have unpack (n : V) {z : V} (hz : z ∈ range (T n)) : ∃ m ∈ (ω : V), z = F n m := by
    obtain ⟨m,edge⟩ := mem_range_iff.mp hz
    exact ⟨m,(parameterGraph_apply F defF _ n m z).mp edge⟩
  have least (n : V) (hn : n ∈ (ω : V)) : IsOrdinal (limit n) :=
    IsOrdinal.sUnion (fun z hz => height.ordinal.of_mem (range_subset_of_mem_function (fn n hn) _ hz))
  have below (n : V) (hn : n ∈ (ω : V)) : (least n hn).toOrdinal ≤ height := by
    intro z hz
    obtain ⟨t,ht,zt⟩ := mem_sUnion_iff.mp hz
    exact height.ordinal.toIsTransitive.transitive t (range_subset_of_mem_function (fn n hn) _ ht) z zt
  have shift (n m : V) (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) :
      F n (SetTheory.succ m) = value (znth h n) (F (SetTheory.succ n) m) := by
    have eq := (add_succ n m hm).trans (succ_add n m hm).symm
    change value (inversePrefix S (finiteTail h n) (SetTheory.succ m)) (znth cuts (add n (SetTheory.succ m))) = _
    rw [split_inverse_prefix sys hn m hm _ (ordIn _ (small _ (add_mem_omega n _ hn (ω_succ_closed hm)))),eq]
    rfl
  have tailLe (n : V) (hn : n ∈ (ω : V)) : limit (SetTheory.succ n) ⊆ limit n := by
    intro z hz
    obtain ⟨v,hv,zv⟩ := mem_sUnion_iff.mp hz
    obtain ⟨m,hm,eq⟩ := unpack (SetTheory.succ n) hv
    refine mem_sUnion_iff.mpr ⟨_,vals n _ (ω_succ_closed hm),?_⟩
    rw [shift n m hn hm]
    exact extensive n hn _ (fBound _ _ (ω_succ_closed hn) hm) z (eq ▸ zv)
  have drop (n : V) (hn : n ∈ (ω : V)) (bad : limit n ∈ height.val) : limit (SetTheory.succ n) ∈ limit n := by
    let k := SetTheory.succ n
    have hk := ω_succ_closed hn
    have inner : limit k ∈ height.val := lt_of_le_of_lt
      (show (least k hk).toOrdinal ≤ (least n hn).toOrdinal from tailLe n hn) (show (least n hn).toOrdinal < height from bad)
    have start : F k 0 = znth cuts k := by
      change value (inversePrefix S (finiteTail h k) 0) (znth cuts (add k 0)) = _
      rw [OpenTuring.OmegaInterpretation.add_zero,inversePrefix_zero]
      exact value_of_entry (kpair_mem_identity_iff.mpr ⟨ordIn _ (small k hk),rfl⟩)
    have inRange : znth cuts k ∈ range (T k) := start ▸ vals k 0 zero_mem_ω
    have moved := moves n hn _ inner (subset_sUnion_of_mem inRange)
    obtain ⟨v,hv,lt⟩ := continuous n hn (T k) (fn k hk) inner _ moved
    obtain ⟨m,hm,rfl⟩ := unpack k hv
    exact mem_sUnion_iff.mpr ⟨_,vals n _ (ω_succ_closed hm),(shift n m hn hm).symm ▸ lt⟩
  have reaches : limit 0 = height.val := by
    by_contra different
    have strict : (least 0 zero_mem_ω).toOrdinal < height := lt_of_le_of_ne (below 0 zero_mem_ω)
      (fun eq => different (congrArg Ordinal.val eq))
    obtain ⟨A,entries⟩ := replacement_exists (ω : V) limit ld
    let bad := A ∩ height.val
    let _ : IsNonempty bad := ⟨limit 0,mem_inter_iff.mpr ⟨(entries _).mpr ⟨0,zero_mem_ω,rfl⟩,strict⟩⟩
    obtain ⟨u,hu,minimal⟩ := SetTheory.foundation bad
    obtain ⟨n,hn,eq⟩ := (entries u).mp (mem_inter_iff.mp hu).1
    have here := (mem_inter_iff.mp hu).2
    rw [eq] at here
    have fall := drop n hn here
    exact minimal _ (mem_inter_iff.mpr ⟨(entries _).mpr ⟨_,ω_succ_closed hn,rfl⟩,height.ordinal.toIsTransitive.transitive _ here _ fall⟩) (eq.symm ▸ fall)
  intro a ha
  obtain ⟨v,hv,av⟩ := mem_sUnion_iff.mp (show a ∈ limit 0 from reaches.symm ▸ ha)
  obtain ⟨m,hm,eq⟩ := unpack 0 hv
  exact ⟨m,hm,by simpa only [F,profile,OpenTuring.OmegaInterpretation.zero_add m hm] using (show a ∈ F 0 m from eq ▸ av)⟩

/-- The ordinal cofinality of a supported tower yields cofinality of
the bounded-rank images used to glue its backward preimage. -/
theorem inverse_rank_cuts_cofinal {S maps cuts D J : V} (height : Ordinal V)
    (sys : CarrierSystem S maps) (ordIn : height.val ⊆ S)
    (rankIn : ∀ u ∈ height.val, cumulativeLevel u ∈ S)
    (small : ∀ n ∈ (ω : V), znth cuts n ∈ height.val)
    (into : ∀ i ∈ (ω : V), ∀ u ∈ height.val, value (znth maps i) u ∈ height.val)
    (extent : ∀ i ∈ (ω : V), ∀ u ∈ height.val, u ⊆ value (znth maps i) u)
    (moves : ∀ i ∈ (ω : V), ∀ u ∈ height.val, znth cuts (SetTheory.succ i) ⊆ u → u ∈ value (znth maps i) u)
    (continuous : ∀ i ∈ (ω : V), ∀ f ∈ height.val ^ (ω : V), ⋃ˢ range f ∈ height.val →
      ∀ y ∈ value (znth maps i) (⋃ˢ range f), ∃ z ∈ range f, y ∈ value (znth maps i) z)
    (rankAction : ∀ i ∈ (ω : V), ∀ u ∈ height.val,
      value (znth maps i) (cumulativeLevel u) = cumulativeLevel (value (znth maps i) u))
    (fn : J ∈ S ^ D) (reads : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y)
    (inside : ∀ n ∈ (ω : V), cumulativeLevel (znth cuts n) ∈ D)
    (fix : ∀ n ∈ (ω : V), ∀ i ∈ (ω : V), n ⊆ i →
      value (znth maps i) (cumulativeLevel (znth cuts n)) = cumulativeLevel (znth cuts n)) :
    ∀ y ∈ cumulativeLevel height.val, ∃ n ∈ (ω : V),
      y ∈ value J (cumulativeLevel (znth cuts n)) ∧ y ⊆ value J (cumulativeLevel (znth cuts n)) := by
  intro y hy
  obtain ⟨b,bh,yb⟩ := (mem_cumulativeLevel height).mp hy
  obtain ⟨n,hn,reach⟩ := cofinal_prefix_images height ordIn sys small into extent moves continuous _ bh
  rw [prefix_from_zero hn] at reach
  have act := prefix_rank_action sys ordIn rankIn into rankAction n hn _ (small n hn)
  have read := inverseValue_at sys hn (rankIn _ (small n hn)) (fix n hn)
  have jeq := inverseValue_unique ((reads _ (inside n hn) _).mp (function_value_entry fn (inside n hn))) read
  let β := (height.ordinal.of_mem bh).toOrdinal
  let α := (height.ordinal.of_mem act.1).toOrdinal
  have yRank : y ∈ cumulativeLevel α.val := (mem_cumulativeLevel α).mpr ⟨β.val,reach,yb⟩
  refine ⟨n,hn,?_⟩
  rw [jeq,act.2]
  exact ⟨yRank,(OpenTuring.SetTheory.Rank.level_transitive α).transitive y yRank⟩

/-- Form the actual lower graph of a supported tower. The same fixed
cut sequence works after any refinement respecting its rank bounds. -/
theorem supported_inverse_graph {S maps cuts : V} (height δ : Ordinal V) (less : δ ≤ height)
    (sys : CarrierSystem S maps) (large : cumulativeLevel height.val ⊆ S)
    (seq : Seq cuts) (len : lh cuts = (ω : V)) (cofinal : δ.val = ⋃ˢ range cuts)
    (small : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (into : ∀ i ∈ (ω : V), ∀ x ∈ cumulativeLevel height.val, value (znth maps i) x ∈ cumulativeLevel height.val)
    (fix : ∀ n ∈ (ω : V), ∀ i ∈ (ω : V), n ⊆ i →
      ∀ a ⊆ cumulativeLevel (znth cuts n), value (znth maps i) a = a) :
    let D := cumulativeLevel δ.val
    let W := cumulativeLevel height.val
    ∃ J ∈ W ^ D,
      (∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y) ∧
      (∀ x ∈ D, ∀ y ∈ D, (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y)) ∧
      (∀ n ∈ (ω : V), cumulativeLevel (znth cuts n) ∈ D) ∧
      (∀ x ∈ D, ∃ n ∈ (ω : V), x ⊆ cumulativeLevel (znth cuts n)) ∧
      ∀ n ∈ (ω : V), ∀ x ⊆ cumulativeLevel (znth cuts n), x ∈ D := by
  let D := cumulativeLevel δ.val
  let W := cumulativeLevel height.val
  have sub : D ⊆ W := cumulativeLevel_mono less
  have bound (x : V) (hx : x ∈ D) : ∃ n ∈ (ω : V), x ⊆ cumulativeLevel (znth cuts n) := by
    obtain ⟨z,hz,bz⟩ := (mem_cumulativeLevel δ).mp hx
    rw [cofinal] at hz
    obtain ⟨y,hy,comp⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n,e⟩ := mem_range_iff.mp hy
    have hn : n ∈ (ω : V) := len ▸ seq.lt_lh_of_mem e
    have point : znth cuts n ∈ δ.val := small n hn
    have zy : z ∈ znth cuts n := (seq.znth_eq_of_mem e).symm ▸ comp
    have zOrd := δ.ordinal.of_mem (δ.ordinal.toIsTransitive.transitive _ point _ zy)
    have nOrd := δ.ordinal.of_mem point
    have order : zOrd.toOrdinal ≤ nOrd.toOrdinal := le_of_lt (show zOrd.toOrdinal < nOrd.toOrdinal from zy)
    exact ⟨n,hn,subset_trans bz (cumulativeLevel_mono order)⟩
  obtain ⟨J,fn,reads,cmp⟩ := inverse_limit_graph (subset_trans sub large) sys (fun x hx => by
    obtain ⟨n,hn,cut⟩ := bound x hx
    exact ⟨n,hn,fun i hi ni => fix n hn i hi ni x cut⟩)
  have retain : ∀ n ∈ (ω : V), ∀ x ∈ W, value (inversePrefix S maps n) x ∈ W := by
    have := inversePrefix_definable S maps
    apply naturalNumber_induction (fun n => ∀ x ∈ W, value (inversePrefix S maps n) x ∈ W) (by definability)
    · intro x hx
      rw [inversePrefix_zero,show value (SetTheory.identity S) x = x from value_of_entry (kpair_mem_identity_iff.mpr ⟨large x hx,rfl⟩)]
      exact hx
    · intro n hn ih x hx
      rw [prefix_apply sys hn (large x hx)]
      exact ih _ (into n hn x hx)
  have narrowed : J ∈ W ^ D := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨u,hu,v,_,eq⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn _ hp)
      obtain ⟨n,hn,atN⟩ := (reads u hu v).mp (eq ▸ hp)
      exact mem_prod_iff.mpr ⟨u,hu,v,atN n hn (subset_refl n) ▸ retain n hn u (sub u hu),eq⟩
    · exact exists_unique_of_mem_function fn
  exact ⟨J,narrowed,reads,cmp,
    fun n hn => (mem_cumulativeLevel δ).mpr ⟨_,small n hn,subset_refl _⟩,bound,
    fun n hn x hx => (mem_cumulativeLevel δ).mpr ⟨_,small n hn,hx⟩⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
