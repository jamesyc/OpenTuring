module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Limit.FiniteTails
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Backward
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Continuity
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Interpolation
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapse

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
open OpenTuring.OmegaInterpretation (add add_succ add_mem_omega)
attribute [local instance] stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

theorem omega_after_cut {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) (ni : n ⊆ i) :
    ∃ j ∈ (ω : V), i = add n j := by
  letI : IsOrdinal n := IsOrdinal.nat hn
  letI : IsOrdinal i := IsOrdinal.nat hi
  rcases IsOrdinal.subset_iff.mp ni with e | lt
  · exact ⟨0,zero_mem_ω,e.symm.trans (OpenTuring.OmegaInterpretation.add_zero n).symm⟩
  · obtain ⟨j,hj,eq⟩ := OpenTuring.OmegaInterpretation.omega_add_difference n i hn hi lt
    exact ⟨_,ω_succ_closed hj,eq⟩

theorem finite_tail_shape (g n : V) : Seq (finiteTail g n) ∧ lh (finiteTail g n) = (ω : V) := by
  let f := finiteTail g n
  have fn : f ∈ range f ^ (ω : V) :=
    parameterGraph_function _ (tailEntry_definable g) _ _ _ (fun i hi =>
      mem_range_of_kpair_mem ((parameterGraph_apply _ (tailEntry_definable g) _ n i _).mpr ⟨hi,rfl⟩))
  let sq : Seq f := ⟨IsFunction.of_mem fn,ω,domain_eq_of_mem_function fn,inferInstance⟩
  exact ⟨sq,sq.lh_eq_of (domain_eq_of_mem_function fn)⟩

theorem finite_tail_cofinal {δ : Ordinal V} {cuts n : V} (hn : n ∈ (ω : V))
    (seq : Seq cuts) (len : lh cuts = (ω : V)) (all : ∀ i ∈ (ω : V), znth cuts i ∈ δ.val)
    (grow : ∀ i ∈ (ω : V), znth cuts i ∈ znth cuts (SetTheory.succ i))
    (reach : δ.val = ⋃ˢ range cuts) :
    δ.val = ⋃ˢ range (finiteTail cuts n) := by
  obtain ⟨sq,sz⟩ := finite_tail_shape cuts n
  have read (i : V) (hi : i ∈ (ω : V)) : znth (finiteTail cuts n) i ∈ δ.val := by
    rw [finiteTail_at _ _ hi]
    exact all _ (add_mem_omega n i hn hi)
  apply SetTheory.subset_antisymm
  · intro y hy
    obtain ⟨z,hz,yz⟩ := mem_sUnion_iff.mp (reach ▸ hy)
    obtain ⟨i,e⟩ := mem_range_iff.mp hz
    have hi := len ▸ seq.lt_lh_of_mem e
    have before := cut_monotone (fun _ ht => δ.ordinal.of_mem (all _ ht)) grow hi _ (add_mem_omega n i hn hi) (time_le_add i n hi hn)
    exact mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (sq.znth (sz.symm ▸ hi)),
      (finiteTail_at _ _ hi).symm ▸ before y ((seq.znth_eq_of_mem e).symm ▸ yz)⟩
  · intro y hy
    obtain ⟨z,hz,yz⟩ := mem_sUnion_iff.mp hy
    obtain ⟨i,e⟩ := mem_range_iff.mp hz
    have zi := (sq.znth_eq_of_mem e) ▸ read i (sz ▸ sq.lt_lh_of_mem e)
    exact δ.ordinal.toIsTransitive.transitive z zi y yz

/-- Keep an internally finite prefix and replace the whole tail. The
result remains a set sequence even if the cut is nonstandard. -/
theorem splice_finite_tail (old new : V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ rows, Seq rows ∧ lh rows = (ω : V) ∧
      (∀ i ∈ n, znth rows i = znth old i) ∧
      ∀ i ∈ (ω : V), znth rows (add n i) = znth new i := by
  let R (i x : V) := (i ∈ n ∧ x = znth old i) ∨
    ∃ j ∈ (ω : V), i = add n j ∧ x = znth new j
  have defined : ℒₛₑₜ-relation[V] R := by unfold R; definability
  have nm : IsOrdinal n := IsOrdinal.nat hn
  have inject {i j : V} (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V)) (eq : add n i = add n j) : i = j := by
    rcases lt_trichotomy (IsOrdinal.nat hi).toOrdinal (IsOrdinal.nat hj).toOrdinal with ij | ij | ji
    · exact (mem_irrefl _ (eq ▸ OpenTuring.OmegaInterpretation.add_lt_add_left i j n hi hj hn ij)).elim
    · exact congrArg Ordinal.val ij
    · exact (mem_irrefl _ (eq ▸ OpenTuring.OmegaInterpretation.add_lt_add_left j i n hj hi hn ji)).elim
  have outside (j : V) (hj : j ∈ (ω : V)) : add n j ∉ n := by
    intro earlier
    rcases lt_trichotomy (IsOrdinal.nat (zero_mem_ω (V := V))).toOrdinal (IsOrdinal.nat hj).toOrdinal with z | z | z
    · have above := OpenTuring.OmegaInterpretation.add_lt_add_left 0 j n zero_mem_ω hj hn z
      rw [OpenTuring.OmegaInterpretation.add_zero] at above
      exact mem_irrefl _ (nm.toIsTransitive.transitive _ earlier _ above)
    · have zj : (0 : V) = j := congrArg Ordinal.val z
      subst j
      rw [OpenTuring.OmegaInterpretation.add_zero] at earlier
      exact mem_irrefl n earlier
    · have impossible : j ∈ (0 : V) := z
      exact not_mem_empty (by simpa only [zero_def] using impossible)
  have total (i : V) (hi : i ∈ (ω : V)) : ∃! x, R i x := by
    rcases lt_trichotomy (IsOrdinal.nat hi).toOrdinal nm.toOrdinal with early | eq | later
    · refine ⟨_,.inl ⟨early,rfl⟩,?_⟩
      rintro x (⟨_,rfl⟩ | ⟨j,hj,rfl,_⟩)
      · rfl
      · exact (outside j hj early).elim
    · have e : i = add n 0 := (congrArg Ordinal.val eq).trans (OpenTuring.OmegaInterpretation.add_zero n).symm
      refine ⟨_,.inr ⟨0,zero_mem_ω,e,rfl⟩,?_⟩
      rintro x (⟨h,_⟩ | ⟨j,hj,atJ,rfl⟩)
      · exact (outside 0 zero_mem_ω (e ▸ h)).elim
      · rw [inject hj zero_mem_ω (atJ.symm.trans e)]
    · obtain ⟨d,hd,atD⟩ := OpenTuring.OmegaInterpretation.omega_add_difference n i hn hi later
      have hd' := ω_succ_closed hd
      refine ⟨_,.inr ⟨_,hd',atD,rfl⟩,?_⟩
      rintro x (⟨h,_⟩ | ⟨j,hj,atJ,rfl⟩)
      · exact (outside _ hd' (atD ▸ h)).elim
      · rw [inject hj hd' (atJ.symm.trans atD)]
  let B := insert (0 : V) (range old ∪ range new)
  have band (f i : V) : znth f i ∈ insert (0 : V) (range f) := by
    by_cases sf : Seq f
    · by_cases hi : i ∈ lh f
      · exact mem_insert.mpr (.inr (mem_range_of_kpair_mem (sf.znth hi)))
      · rw [znth_prop_not (.inr hi)]
        exact mem_insert.mpr (.inl rfl)
    · rw [znth_prop_not (.inl sf)]
      exact mem_insert.mpr (.inl rfl)
  have bounded (i : V) (_ : i ∈ (ω : V)) (x : V) (hx : R i x) : x ∈ B := by
    rcases hx with ⟨_,rfl⟩ | ⟨j,_,_,rfl⟩
    · rcases mem_insert.mp (band old i) with e | e
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inl e)))
    · rcases mem_insert.mp (band new j) with e | e
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inr e)))
  obtain ⟨rows,fn,read⟩ := relation_graph_exists (ω : V) B R defined total bounded
  have sq : Seq rows := ⟨IsFunction.of_mem fn,ω,domain_eq_of_mem_function fn,inferInstance⟩
  refine ⟨rows,sq,sq.lh_eq_of (domain_eq_of_mem_function fn),fun i hi => ?_,fun i hi => ?_⟩
  · exact sq.znth_eq_of_mem ((read i ((IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi) _).mpr (.inl ⟨hi,rfl⟩))
  · exact sq.znth_eq_of_mem ((read _ (add_mem_omega n i hn hi) _).mpr (.inr ⟨i,hi,rfl,rfl⟩))

/-- Split a composition at the retained prefix of the old tower. Both
pieces may have nonstandard internal finite length. -/
theorem inverse_prefix_split_at {S rows tail n : V} (all : CarrierSystem S rows) (later : CarrierSystem S tail)
    (hn : n ∈ (ω : V)) (same : ∀ i ∈ (ω : V), znth rows (add n i) = znth tail i) :
    ∀ i ∈ (ω : V), ∀ x ∈ S,
      value (inversePrefix S rows (add n i)) x =
      value (inversePrefix S rows n) (value (inversePrefix S tail i) x) := by
  have := inversePrefix_definable S rows
  have := inversePrefix_definable S tail
  apply naturalNumber_induction (fun i => ∀ x ∈ S, value (inversePrefix S rows (add n i)) x =
    value (inversePrefix S rows n) (value (inversePrefix S tail i) x)) (by definability)
  · intro x hx
    rw [OpenTuring.OmegaInterpretation.add_zero,inversePrefix_zero,
      show value (SetTheory.identity S) x = x from value_of_entry (kpair_mem_identity_iff.mpr ⟨hx,rfl⟩)]
  · intro i hi ih x hx
    rw [add_succ n i hi,prefix_apply all (add_mem_omega n i hn hi) hx,same i hi,prefix_apply later hi hx]
    exact ih _ (mem_of_mem_functions (later.function i hi) (function_value_entry (later.function i hi) hx)).2

/-- Apply the prefix calculation to stable lower graph values. -/
theorem split_stable_value {S rows tail n x y z : V} (all : CarrierSystem S rows) (later : CarrierSystem S tail)
    (hn : n ∈ (ω : V)) (hx : x ∈ S) (same : ∀ i ∈ (ω : V), znth rows (add n i) = znth tail i)
    (full : InverseValue S rows x y) (rest : InverseValue S tail x z) :
    y = value (inversePrefix S rows n) z := by
  obtain ⟨i,hi,readI⟩ := full
  obtain ⟨j,hj,readJ⟩ := rest
  obtain ⟨m,hm,im,jm⟩ := common_time hi hj
  have fullTime := add_mem_omega n m hn hm
  rw [← readI _ fullTime (subset_trans im (time_le_add m n hm hn)),
    inverse_prefix_split_at all later hn same m hm x hx,readJ m hm jm]

/-- Lifted images factor over the same retained prefix. Cofinality
of the full cut images lets bounded intersection compute the lift. -/
theorem carrierLift_prefix_split {D W J K A : V} (tr : IsTransitive W) (small : D ⊆ W)
    (jf : J ∈ W ^ D) (kf : K ∈ W ^ D)
    (subsets : ∀ d ∈ D, ∀ a ⊆ d, a ∈ D)
    (mono : ∀ a ∈ D, ∀ b ∈ D, a ⊆ b → value K a ⊆ value K b)
    (inter : ∀ a ∈ D, ∀ b ∈ D, value K (a ∩ b) = value K a ∩ value K b)
    (f : V → V) (into : f (carrierLift W K A) ⊆ W)
    (fMono : ∀ a ∈ ℘ W, ∀ b ∈ ℘ W, a ⊆ b → f a ⊆ f b)
    (fInter : ∀ a ∈ ℘ W, ∀ b ∈ ℘ W, f (a ∩ b) = f a ∩ f b)
    (factor : ∀ d ∈ D, value J d = f (value K d))
    (cover : ∀ y ∈ W, ∃ d ∈ D, y ∈ value J d) :
    carrierLift W J A = f (carrierLift W K A) := by
  letI := IsFunction.of_mem jf
  have power (d : V) (hd : d ∈ D) : value K d ∈ ℘ W := mem_power_iff.mpr
    (tr.transitive _ (mem_of_mem_functions kf (function_value_entry kf hd)).2)
  have liftP : carrierLift W K A ∈ ℘ W :=
    mem_power_iff.mpr fun y hy => ((lift_reads W K A y).mp hy).1
  have clip (d : V) (hd : d ∈ D) : A ∩ d ∈ D := subsets d hd _ (fun _ e => (mem_inter_iff.mp e).2)
  have cut (d : V) (hd : d ∈ D) := lift_inter_cut (A := A) kf small tr subsets hd mono inter
  apply mem_ext_iff.mpr
  intro y
  rw [lift_reads]
  constructor
  · rintro ⟨_,d,dw,z,edge,yz⟩
    have hAd := (mem_of_mem_functions jf edge).1
    have clipP := power _ hAd
    have eq := (value_of_entry edge).symm.trans (factor _ hAd)
    apply fMono _ clipP _ liftP _ y (eq ▸ yz)
    intro x hx
    exact (lift_reads W K A x).mpr ⟨(mem_power_iff.mp clipP) x hx,d,dw,_,function_value_entry kf hAd,hx⟩
  · intro hy
    have yw := into y hy
    obtain ⟨d,hd,hit⟩ := cover y yw
    refine ⟨yw,d,small d hd,_,function_value_entry jf (clip d hd),?_⟩
    rw [factor _ (clip d hd),← cut d hd,fInter _ liftP _ (power d hd)]
    exact mem_inter_iff.mpr ⟨hy,(factor d hd) ▸ hit⟩

/-- Restricting the prefix to a smaller invariant set gives the
same action as composing the already restricted factors. -/
theorem prefix_restrict_agrees {C S maps small : V} (sub : C ⊆ S)
    (sys : CarrierSystem S maps) (localSys : CarrierSystem C small)
    (agree : ∀ i ∈ (ω : V), ∀ x ∈ C, value (znth maps i) x = value (znth small i) x) :
    ∀ n ∈ (ω : V), ∀ x ∈ C,
      value (inversePrefix S maps n) x = value (inversePrefix C small n) x := by
  have := inversePrefix_definable S maps
  have := inversePrefix_definable C small
  apply naturalNumber_induction (fun n => ∀ x ∈ C, value (inversePrefix S maps n) x =
      value (inversePrefix C small n) x) (by definability)
  · intro x hx
    rw [inversePrefix_zero,inversePrefix_zero]
    exact (value_of_entry (kpair_mem_identity_iff.mpr ⟨sub x hx,rfl⟩)).trans
      (value_of_entry (kpair_mem_identity_iff.mpr ⟨hx,rfl⟩)).symm
  · intro i hi ih x hx
    rw [prefix_apply sys hi (sub x hx),prefix_apply localSys hi hx,agree i hi x hx]
    exact ih _ (mem_of_mem_functions (localSys.function i hi) (function_value_entry (localSys.function i hi) hx)).2

/-- The backward chart name at a finite prefix provides a chart onto the
same target. This avoids requiring the chart itself to be fixed. -/
theorem prefix_chart {S C D maps charts q n : V} (trS : IsTransitive S) (trD : IsTransitive D)
    (cD : C ∈ D) (dS : D ∈ S)
    (full : letI : Nonempty (Domain E S) := ⟨⟨D,dS⟩⟩; (Domain E S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (sys : CarrierSystem S maps) (mapsCode : ∀ i ∈ (ω : V), CodedElementary S (znth maps i))
    (fixD : ∀ i ∈ (ω : V), value (znth maps i) D = D)
    (fixC : ∀ i ∈ (ω : V), value (znth maps i) C = C)
    (chartFn : q ∈ D ^ C) (onto : range q = D)
    (starts : znth charts 0 = q) (inside : ∀ i ∈ (ω : V), znth charts i ∈ S)
    (steps : ∀ i ∈ (ω : V), value (znth maps i) (znth charts (SetTheory.succ i)) = znth charts i)
    (hn : n ∈ (ω : V)) :
    ∃ (initial : Domain E D → Domain E D) (head : Domain E C → Domain E C)
      (prior : Domain E C → Domain E D),
      Elementary (domainMem D) initial ∧ initial ⟨C,cD⟩ = ⟨C,cD⟩ ∧ Function.Surjective prior ∧
      (∀ b, (head b).val = value (inversePrefix S maps n) b.val) ∧
      (∀ b, (head b).val = (initial ⟨b.val,trD.transitive C cD _ b.property⟩).val) ∧
      ∀ b, value q (head b).val = (initial (prior b)).val := by
  let g := inversePrefix S maps n
  have gf := prefix_function sys n hn
  have gc := prefix_coded sys mapsCode n hn
  have cS := trS.transitive D dS C cD
  have fixed (x : V) (xS : x ∈ S) (fix : ∀ i ∈ (ω : V), value (znth maps i) x = x) :
      value g x = x := by
    have := inversePrefix_definable S maps
    apply naturalNumber_induction (fun i => value (inversePrefix S maps i) x = x) (by definability) _ _ n hn
    · rw [inversePrefix_zero]
      exact value_of_entry (kpair_mem_identity_iff.mpr ⟨xS,rfl⟩)
    · intro i hi ih
      rw [prefix_apply sys hi xS,fix i hi,ih]
  have gD := fixed D dS fixD
  have gC := fixed C cS fixC
  have chartImage : value g (znth charts n) = q := by
    have := inversePrefix_definable S maps
    apply naturalNumber_induction (fun i => value (inversePrefix S maps i) (znth charts i) = q) (by definability) _ _ n hn
    · rw [inversePrefix_zero]
      exact (value_of_entry (kpair_mem_identity_iff.mpr ⟨inside 0 zero_mem_ω,rfl⟩)).trans starts
    · intro i hi ih
      rw [prefix_apply sys hi (inside _ (ω_succ_closed hi)),steps i hi,ih]
  let P (x : V) := x ∈ S
  letI : TransitiveClass P := ⟨fun ha hb => trS.transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨D,dS⟩⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let d : Subtype P := ⟨D,dS⟩
  let c : Subtype P := ⟨C,cS⟩
  let p : Subtype P := ⟨znth charts n,inside n hn⟩
  let z : Subtype P := ⟨q,starts ▸ inside 0 zero_mem_ω⟩
  obtain ⟨j,graph,elem⟩ := gc.decoded_elementary
  have reads (x : Subtype P) : (j x).val = value g x.val :=
    (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry gf x.property))
  have jd : j d = d := Subtype.ext ((reads d).trans gD)
  have jc : j c = c := Subtype.ext ((reads c).trans gC)
  have jq : j p = z := Subtype.ext ((reads p).trans chartImage)
  have law := SetTheoryMap.relation elem OpenTuring.SetTheory.Graphs.functionGraph_defines ![p,d,c]
  change p ∈ d ^ c ↔ j p ∈ j d ^ j c at law
  rw [jd,jc,jq] at law
  have zf := (class_function_iff z c d).mpr chartFn
  have pfModel := law.mpr zf
  have pf := (class_function_iff p c d).mp pfModel
  have imageRange : j (range p) = range (j p) := SetTheoryMap.preservesFunction elem range.defined ![p]
  have jrange : j (range p) = j d := by
    rw [imageRange,jq,jd]
    exact Subtype.ext ((class_range_val z).trans onto)
  have compares := elem (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![range p,d]
  change (range p = d ↔ j (range p) = j d) at compares
  have rangeEq := compares.mpr jrange
  have pon : range p.val = D := (class_range_val p).symm.trans (congrArg Subtype.val rangeEq)
  have rf := (fixed_carrier_factor trS dS gf gc gD).1
  obtain ⟨initial,acts,elementary⟩ := (fixed_carrier_coded trS trD dS gf gc gD).decoded_elementary
  have init (x : Domain E D) : (initial x).val = value g x.val := by
    have atR := (acts.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry rf x.property))
    exact atR.trans ((fixed_carrier_factor trS dS gf gc gD).2.1 x.val x.property)
  have hi (x : Domain E C) : value g x.val ∈ C := by
    have cmp := prefix_compares sys (R := fun a b : V => a ∈ b) (by definability)
      (fun i ht a ha b hb => (sys.compares i ht a ha b hb).2) n hn
      x.val (trS.transitive C cS _ x.property) C cS
    have member := cmp.mp x.property
    rw [gC] at member
    exact member
  let head (x : Domain E C) : Domain E C := ⟨value g x.val,hi x⟩
  let prior (x : Domain E C) : Domain E D := ⟨value p.val x.val,
    (mem_of_mem_functions pf (function_value_entry pf x.property)).2⟩
  refine ⟨initial,head,prior,elementary,Subtype.ext ((init ⟨C,cD⟩).trans gC),?_,fun _ => rfl,
    fun x => (init ⟨x.val,trD.transitive C cD _ x.property⟩).symm,?_⟩
  · intro x
    have member : x.val ∈ range p.val := by rw [pon]; exact x.property
    obtain ⟨a,atA⟩ := mem_range_iff.mp member
    letI := IsFunction.of_mem pf
    exact ⟨⟨a,(mem_of_mem_functions pf atA).1⟩,Subtype.ext (value_of_entry atA)⟩
  · intro x
    let a : Subtype P := ⟨x.val,trS.transitive C cS _ x.property⟩
    have eq := SetTheoryMap.preservesFunction elem value.defined ![p,a]
    have entryVal {u v d c : Subtype P} (fn : u ∈ d ^ c) (hv : v ∈ c) :
        (value u v).val = value u.val v.val := by
      letI := IsFunction.of_mem ((class_function_iff u c d).mp fn)
      exact (value_of_entry ((class_entry_iff _ _ _).mp (function_value_entry fn hv))).symm
    have aa : j a ∈ c := by
      rw [← jc]
      exact (elem.mem_iff a c).mp x.property
    have v : value g (value p.val x.val) = value q (value g x.val) := calc
      value g (value p.val x.val) = value g (value p a).val :=
        congrArg (value g) (entryVal pfModel (show a ∈ c from x.property)).symm
      _ = (j (value p a)).val := (reads (value p a)).symm
      _ = (value z (j a)).val := congrArg Subtype.val (eq.trans (congrArg (fun t => value t (j a)) jq))
      _ = value q (value g x.val) := (entryVal zf aa).trans (congrArg (value q) (reads a))
    exact v.symm.trans (init (prior x)).symm

end OpenTuring.Theory.I0.Iteration.InverseReflection
