module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Core
public import OpenTuring.Theory.I0.Iteration.InverseReflection.CofinalRoots
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Policy
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PrefixChart
public import OpenTuring.Theory.I0.Iteration.InverseReflection.ReserveModel

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
attribute [local instance] stageSetStructure
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.OmegaInterpretation (add succ_add add_mem_omega)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A row carries its reserve index, critical point, and graph. -/
@[expose] noncomputable def towerDegree (rows n : V) : V := kpair.π₁ (znth rows n)
@[expose] noncomputable def towerCritical (rows n : V) : V := kpair.π₁ (kpair.π₂ (znth rows n))
@[expose] noncomputable def towerFactor (rows n : V) : V := kpair.π₂ (kpair.π₂ (znth rows n))

/-- Supporting cuts and backward chart names remain fixed across all
members of the family. Only the rows and their reserve depths vary. -/
@[expose] def SupportedTower (W C H orbit levels locks cuts names rows : V) : Prop :=
  Seq rows ∧ lh rows = (ω : V) ∧
  (∀ b ∈ (ω : V), ∃ n ∈ (ω : V), ∀ i ∈ (ω : V), n ⊆ i → b ∈ towerDegree rows i) ∧
  ∀ n ∈ (ω : V), let d := towerDegree rows n; let c := towerCritical rows n; let k := towerFactor rows n
    d ∈ (ω : V) ∧ (2 : V) ∈ d ∧ CriticalFactor (znth levels d) c k ∧
    FactorAction (value k) W C H orbit (znth locks d) c ∧
    znth cuts n ∈ c ∧ c ⊆ znth cuts (SetTheory.succ n) ∧
    value k (znth names (SetTheory.succ n)) = znth names n

private def towerSentence : SetTheorySemisentence 9 :=
  “rows W C H orbit levels locks cuts names. ∃ N u o t,
    !isω N ∧ !isEmpty u ∧ !succ.dfn o u ∧ !succ.dfn t o ∧ !seq.dfn rows ∧ !lh.dfn N rows ∧
    (∀ b ∈ N, ∃ n ∈ N, ∀ i ∈ N, !isSubsetOf n i → ∃ r d, !znth.dfn r rows i ∧ !kpair.π₁.dfn d r ∧ b ∈ d) ∧
    ∀ n ∈ N, ∃ r d p c g S L a m z x y,
      !znth.dfn r rows n ∧ !kpair.π₁.dfn d r ∧ !kpair.π₂.dfn p r ∧ !kpair.π₁.dfn c p ∧ !kpair.π₂.dfn g p ∧
      d ∈ N ∧ t ∈ d ∧ !znth.dfn S levels d ∧ !criticalFactorDef S c g ∧ !znth.dfn L locks d ∧
      !actionDef g c W C H orbit L ∧ !znth.dfn a cuts n ∧ a ∈ c ∧ !succ.dfn m n ∧ !znth.dfn z cuts m ∧
      !isSubsetOf c z ∧ !znth.dfn x names m ∧ !znth.dfn y names n ∧ !value.dfn y g x”

private theorem towerSentence_defines : Defined (fun v : Fin 9 → V =>
    SupportedTower (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0)) towerSentence := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have two : (2 : V) = SetTheory.succ (SetTheory.succ ∅) := rfl
  refine .mk fun v => ?_
  simp [towerSentence,SupportedTower,towerDegree,towerCritical,towerFactor,ω.defined.iff,succ.defined.iff,empty.iff,
    seq.defined.iff,lh.defined.iff,znth.defined.iff,kpair.π₁.defined.iff,kpair.π₂.defined.iff,
    criticalFactor_defines.iff,action_defines.iff,value.defined.iff,Subset.defined_isSubsetOf.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm,← two]

private theorem tower_definable (W C H orbit levels locks cuts names : V) :
    ℒₛₑₜ-predicate[V] (SupportedTower W C H orbit levels locks cuts names) := by
  let slots : Fin 9 → SetTheorySemiterm V 1 := ![#0,&W,&C,&H,&orbit,&levels,&locks,&cuts,&names]
  refine ⟨(Rew.embSubsts slots) ▹ towerSentence,fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val v id ∘ slots = ![v 0,W,C,H,orbit,levels,locks,cuts,names] := by funext i; fin_cases i <;> rfl
  rw [env]
  simpa [Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using
    (towerSentence_defines (V := V)).iff ![v 0,W,C,H,orbit,levels,locks,cuts,names]

/-- A member of the family is the carrier lift of the stabilized lower
graph from a supported tower. Its common-carrier graph sequence is
an actual set, so the tower may be used in forcing conditions. -/
@[expose] def SupportedTowerGraph (W C H orbit levels locks cuts names D f : V) : Prop :=
  ∃ rows maps J, SupportedTower W C H orbit levels locks cuts names rows ∧
    (∀ n ∈ (ω : V), znth maps n = (towerFactor rows n) ↾ C) ∧ J ∈ W ^ D ∧
    (∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue C maps x y) ∧
    ∀ x ∈ ℘ D, value f x = carrierLift W J x

/-- All supported maps form one set in the ground model. -/
theorem supported_tower_family (W C H orbit levels locks cuts names D : V) :
    ∃ (family : V), ∀ (f : V), f ∈ family ↔ f ∈ C ^ (℘ D) ∧ SupportedTowerGraph W C H orbit levels locks cuts names D f := by
  letI := tower_definable W C H orbit levels locks cuts names
  have inverseDef : ℒₛₑₜ-relation₃[V] (InverseValue C) := by
    have := prefix_all_definable (V := V)
    unfold InverseValue
    definability
  letI := inverseDef
  letI := carrierLift_definable W
  let restricted (rows maps : V) := ∀ n ∈ (ω : V), znth maps n = (towerFactor rows n) ↾ C
  let stable (maps J : V) := ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue C maps x y
  let lifted (J f : V) := ∀ x ∈ ℘ D, value f x = carrierLift W J x
  have factorDef : ℒₛₑₜ-function₂[V] (towerFactor : V → V → V) := by unfold towerFactor; definability
  have restrictDef : ℒₛₑₜ-relation[V] restricted := by
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 0 ∈ (ω : V)) := by definability
    have reads : (ℒₛₑₜ).Definable (fun v : Fin 3 → V =>
        znth (v 2) (v 0) = (towerFactor (v 1) (v 0)) ↾ C) := by definability
    exact Definable.all (Definable.imp inside reads)
  have stableDef : ℒₛₑₜ-relation[V] stable := by
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 0 ∈ D) := by definability
    have entry : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => (⟨v 1,v 0⟩ₖ : V) ∈ v 3) := by definability
    have limit : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => InverseValue C (v 2) (v 1) (v 0)) :=
      DefinableRel₃.comp (P := InverseValue C) (DefinableFunction.projection 2)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have reads : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∀ y,
        (⟨v 0,y⟩ₖ : V) ∈ v 2 ↔ InverseValue C (v 1) (v 0) y) :=
      Definable.all (Definable.biconditional entry limit)
    exact Definable.all (Definable.imp inside reads)
  have liftDef : ℒₛₑₜ-relation[V] lifted := by
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 0 ∈ ℘ D) := by definability
    have reads : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => value (v 2) (v 0) = carrierLift W (v 1) (v 0)) := by definability
    exact Definable.all (Definable.imp inside reads)
  have law : ℒₛₑₜ-predicate[V] (SupportedTowerGraph W C H orbit levels locks cuts names D) := by
    letI := restrictDef
    letI := stableDef
    letI := liftDef
    have a : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => SupportedTower W C H orbit levels locks cuts names (v 2)) :=
      DefinablePred.comp (P := SupportedTower W C H orbit levels locks cuts names) (DefinableFunction.projection 2)
    have b : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => restricted (v 2) (v 1)) :=
      DefinableRel.comp (P := restricted) (DefinableFunction.projection 2) (DefinableFunction.projection 1)
    have c : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ W ^ D) := by definability
    have d : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => stable (v 1) (v 0)) :=
      DefinableRel.comp (P := stable) (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have e : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => lifted (v 0) (v 3)) :=
      DefinableRel.comp (P := lifted) (DefinableFunction.projection 0) (DefinableFunction.projection 3)
    exact Definable.exs (Definable.exs (Definable.exs (Definable.and a (Definable.and b (Definable.and c (Definable.and d e))))))
  exact ⟨sep (C ^ (℘ D)) _ law,fun _ => mem_sep_iff⟩

/-- The seed's critical points determine one permanent supporting
sequence. All later refinements use these same source-rank cuts. -/
theorem support_seed_tower {W C H orbit levels locks g κ β roots names : V}
    (κOrd : IsOrdinal κ) (βκ : β ∈ κ)
    (depthTwo : ∀ n ∈ (ω : V), (2 : V) ∈ SetTheory.succ (SetTheory.succ (SetTheory.succ n)))
    (seed : ∀ n ∈ (ω : V), let i := SetTheory.succ (SetTheory.succ (SetTheory.succ n))
      let r := znth roots n
      TailRootRow W C H orbit (znth locks i) (znth levels i) g κ β ∅ (kpair.π₁ r) (kpair.π₂ r) ∧
      znth names n ∈ znth levels 2 ∧ value (kpair.π₂ r) (znth names (SetTheory.succ n)) = znth names n ∧
      kpair.π₁ r ∈ kpair.π₁ (znth roots (SetTheory.succ n))) :
    ∃ δ : Ordinal V, β ∈ δ.val ∧ δ ≤ κOrd.toOrdinal ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧ ∃ cuts rows,
      Seq cuts ∧ lh cuts = (ω : V) ∧ δ.val = ⋃ˢ range cuts ∧
      znth cuts 0 = β ∧ (∀ n ∈ (ω : V), znth cuts n ∈ δ.val) ∧ SupportedTower W C H orbit levels locks cuts names rows := by
  let depth (n : V) := SetTheory.succ (SetTheory.succ (SetTheory.succ n))
  have ddef : ℒₛₑₜ-function₁[V] (fun n => (⟨depth n,znth roots n⟩ₖ : V)) := by unfold depth; definability
  obtain ⟨rows,rs,rl,reads⟩ := sequence_of_natural_function _ ddef
  have cdef : ℒₛₑₜ-function₁[V] (fun n => kpair.π₁ (znth roots n)) := by definability
  obtain ⟨crit,_,_,critAt⟩ := sequence_of_natural_function _ cdef
  let first := (∅ : V) ⁀' β
  have o : (1 : V) ∈ (ω : V) := ofNat_mem_ω 1
  obtain ⟨cuts,cs,cl,zeroAt,laterAt⟩ := splice_finite_tail first crit o
  have zero : znth cuts 0 = β := by
    rw [zeroAt 0 (show (0 : V) ∈ (1 : V) from mem_succ_self (0 : V))]
    have sq : Seq (∅ : V) := by simp
    apply (sq.seqCons β).znth_eq_of_mem
    apply mem_insert.mpr
    left
    rw [lh_empty,zero_def]
  have next (n : V) (hn : n ∈ (ω : V)) : znth cuts (SetTheory.succ n) = kpair.π₁ (znth roots n) := by
    have addOne : add (1 : V) n = SetTheory.succ n := by
      change add (SetTheory.succ (0 : V)) n = _
      rw [succ_add _ _ hn,OpenTuring.OmegaInterpretation.zero_add _ hn]
    rw [← addOne,laterAt n hn,critAt n hn]
  have all (n : V) (hn : n ∈ (ω : V)) : znth cuts n ∈ κ := by
    rcases natural_zero_or_succ n hn with rfl | ⟨m,hm,rfl⟩
    · exact zero.symm ▸ βκ
    · exact (next m hm).symm ▸ (seed m hm).1.1
  have rise (n : V) (hn : n ∈ (ω : V)) : znth cuts n ∈ kpair.π₁ (znth roots n) := by
    rcases natural_zero_or_succ n hn with rfl | ⟨m,hm,rfl⟩
    · exact zero.symm ▸ (seed 0 zero_mem_ω).1.2.1
    · exact (next m hm).symm ▸ (seed m hm).2.2.2
  have ranged {x : V} (hx : x ∈ range cuts) : x ∈ κ := by
    obtain ⟨n,e⟩ := mem_range_iff.mp hx
    exact (cs.znth_eq_of_mem e) ▸ all n (cl ▸ cs.lt_lh_of_mem e)
  let δ := (IsOrdinal.sUnion (fun x (hx : x ∈ range cuts) => κOrd.of_mem (ranged hx))).toOrdinal
  have δκ : δ ≤ κOrd.toOrdinal := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := mem_sUnion_iff.mp hx
    exact κOrd.toIsTransitive.transitive y (ranged hy) x xy
  have cutIn (n : V) (hn : n ∈ (ω : V)) : znth cuts n ∈ δ.val :=
    mem_sUnion_iff.mpr ⟨_,mem_range_of_kpair_mem (cs.znth (cl.symm ▸ ω_succ_closed hn)),(next n hn).symm ▸ rise n hn⟩
  have closed : OpenTuring.SetTheory.Rank.SuccClosed δ := by
    intro b bh
    obtain ⟨y,hy,byY⟩ := mem_sUnion_iff.mp (show b.val ∈ δ.val from bh)
    obtain ⟨n,e⟩ := mem_range_iff.mp hy
    have hn : n ∈ (ω : V) := cl ▸ cs.lt_lh_of_mem e
    have yd : y ∈ δ.val := (cs.znth_eq_of_mem e) ▸ cutIn n hn
    let o := (δ.ordinal.of_mem yd).toOrdinal
    have le : b.succ ≤ o := Ordinal.subset_succ_iff.mpr byY
    exact lt_of_le_of_lt le (show o < δ from yd)
  have degree (n : V) (hn : n ∈ (ω : V)) : towerDegree rows n = depth n := by
    simp only [towerDegree,reads n hn,kpair.π₁_kpair]
  refine ⟨δ,zero ▸ cutIn 0 zero_mem_ω,δκ,closed,cuts,rows,cs,cl,rfl,zero,cutIn,rs,rl,?_,?_⟩
  · intro b hb
    refine ⟨b,hb,fun i hi bi => ?_⟩
    rw [degree i hi]
    letI : IsOrdinal b := IsOrdinal.nat hb
    letI : IsOrdinal i := IsOrdinal.nat hi
    exact mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp bi)))))
  · intro n hn
    dsimp only
    rw [degree n hn]
    have cAt : towerCritical rows n = kpair.π₁ (znth roots n) := by
      simp only [towerCritical,reads n hn,kpair.π₂_kpair]
    have kAt : towerFactor rows n = kpair.π₂ (znth roots n) := by
      simp only [towerFactor,reads n hn,kpair.π₂_kpair]
    rw [cAt,kAt,next n hn]
    exact ⟨ω_succ_closed (ω_succ_closed (ω_succ_closed hn)),depthTwo n hn,(seed n hn).1.2.2.1,
      (seed n hn).1.2.2.2.2.2.1,rise n hn,subset_refl _,(seed n hn).2.2.1⟩

/-- Choose a finite prefix after which a degree can be spent at every
row. The tail and all of its lower reserve indices are internal sets. -/
theorem supported_tower_tail {W C H orbit levels locks cuts names rows : V}
    (tower : SupportedTower W C H orbit levels locks cuts names rows) :
    ∃ n ∈ (ω : V), ∃ tail degrees,
      SupportedTower W C H orbit levels locks (finiteTail cuts n) (finiteTail names n) tail ∧
      (∀ i ∈ (ω : V), znth tail i = znth rows (add n i)) ∧
      ∀ i ∈ (ω : V), znth degrees i ∈ (ω : V) ∧ (2 : V) ∈ znth degrees i ∧
        towerDegree tail i = SetTheory.succ (znth degrees i) := by
  have three : (3 : V) ∈ (ω : V) := ofNat_mem_ω 3
  obtain ⟨n,hn,late⟩ := tower.2.2.1 3 three
  have d : ℒₛₑₜ-function₁[V] (fun i => znth rows (add n i)) := by definability
  obtain ⟨tail,ts,tl,read⟩ := sequence_of_natural_function _ d
  have u (i : V) (hi : i ∈ (ω : V)) : add n i ∈ (ω : V) := add_mem_omega n i hn hi
  have shift (i : V) (hi : i ∈ (ω : V)) : add n (SetTheory.succ i) = SetTheory.succ (add n i) :=
    OpenTuring.OmegaInterpretation.add_succ n i hi
  have atN (i : V) (hi : i ∈ (ω : V)) : n ⊆ add n i := by
    rw [OpenTuring.OmegaInterpretation.add_comm n i hn hi]
    exact time_le_add n i hn hi
  let R (i k : V) := k ∈ (ω : V) ∧ towerDegree tail i = SetTheory.succ k
  have defR : ℒₛₑₜ-relation[V] R := by unfold R towerDegree; definability
  have total (i : V) (hi : i ∈ (ω : V)) : ∃! k, R i k := by
    have depth : towerDegree tail i ∈ (ω : V) := by
      unfold towerDegree
      rw [read i hi]
      exact (tower.2.2.2 _ (u i hi)).1
    have enough : (3 : V) ∈ towerDegree tail i := by
      unfold towerDegree
      rw [read i hi]
      exact late _ (u i hi) (atN i hi)
    rcases natural_zero_or_succ _ depth with zero | ⟨k,hk,fits⟩
    · rw [zero,zero_def] at enough
      exact (not_mem_empty enough).elim
    · exact ⟨k,⟨hk,fits⟩,fun j eq => succ_inj.mp (eq.2.symm.trans fits)⟩
  obtain ⟨degrees,fn,report⟩ := relation_graph_exists (ω : V) (ω : V) R defR total (fun _ _ _ law => law.1)
  have seqD : Seq degrees := ⟨IsFunction.of_mem fn,ω,domain_eq_of_mem_function fn,inferInstance⟩
  have lenD := seqD.lh_eq_of (domain_eq_of_mem_function fn)
  refine ⟨n,hn,tail,degrees,⟨ts,tl,?_,?_⟩,read,?_⟩
  · intro b hb
    obtain ⟨j,hj,later⟩ := tower.2.2.1 b hb
    refine ⟨j,hj,fun i hi ji => ?_⟩
    unfold towerDegree
    rw [read i hi]
    exact later _ (u i hi) (subset_trans ji (time_le_add i n hi hn))
  · intro i hi
    dsimp only
    unfold towerDegree towerCritical towerFactor
    rw [read i hi,finiteTail_at _ _ hi,finiteTail_at _ _ (ω_succ_closed hi),finiteTail_at _ _ hi,
      finiteTail_at _ _ (ω_succ_closed hi),shift i hi]
    exact tower.2.2.2 _ (u i hi)
  · intro i hi
    have facts := (report i hi _).mp (seqD.znth (lenD.symm ▸ hi))
    have large : (3 : V) ∈ towerDegree tail i := by
      unfold towerDegree
      rw [read i hi]
      exact late _ (u i hi) (atN i hi)
    have two : (2 : V) ∈ (3 : V) := mem_succ_self (2 : V)
    rw [facts.2] at large
    refine ⟨facts.1,?_,facts.2⟩
    rcases mem_succ_iff.mp large with eq | member
    · exact eq ▸ two
    · exact (IsOrdinal.nat facts.1).toIsTransitive.transitive _ member _ two

/-- Replace the tail of the old tower while leaving every row of the
selected prefix unchanged. The permanent source cuts and chart thread
are the same for both towers. -/
theorem splice_supported_tower {W C H orbit levels locks cuts names rows tail n : V}
    (hn : n ∈ (ω : V))
    (before : SupportedTower W C H orbit levels locks cuts names rows)
    (after : SupportedTower W C H orbit levels locks (finiteTail cuts n) (finiteTail names n) tail) :
    ∃ refined, SupportedTower W C H orbit levels locks cuts names refined ∧
      (∀ i ∈ n, znth refined i = znth rows i) ∧
      (∀ i ∈ (ω : V), znth refined (add n i) = znth tail i) := by
  obtain ⟨refined,rs,rl,head,rest⟩ := splice_finite_tail rows tail hn
  refine ⟨refined,⟨rs,rl,?_,?_⟩,head,rest⟩
  · intro b hb
    obtain ⟨j,hj,depth⟩ := after.2.2.1 b hb
    have combine : add n j ∈ (ω : V) := add_mem_omega n j hn hj
    refine ⟨add n j,combine,fun i hi ji => ?_⟩
    have nLe : n ⊆ add n j := by
      rw [OpenTuring.OmegaInterpretation.add_comm n j hn hj]
      exact time_le_add n j hn hj
    obtain ⟨k,hk,atI⟩ := omega_after_cut hn hi (subset_trans nLe ji)
    have late : j ⊆ k := by
      letI : IsOrdinal j := IsOrdinal.nat hj
      letI : IsOrdinal k := IsOrdinal.nat hk
      rcases IsOrdinal.mem_trichotomy j k with le | same | lt
      · exact (IsOrdinal.subset_iff.mpr (.inr le))
      · exact (IsOrdinal.subset_iff.mpr (.inl same))
      · have bad := OpenTuring.OmegaInterpretation.add_lt_add_left _ _ n hk hj hn lt
        have both : add n k ∈ add n k := by
          rw [← atI] at bad ⊢
          exact ji _ bad
        exact (mem_irrefl _ both).elim
    unfold towerDegree
    rw [atI,rest k hk]
    exact depth k hk late
  · intro i hi
    letI : IsOrdinal n := IsOrdinal.nat hn
    letI : IsOrdinal i := IsOrdinal.nat hi
    by_cases early : i ∈ n
    · dsimp only
      unfold towerDegree towerCritical towerFactor
      rw [head i early]
      exact before.2.2.2 i hi
    · have nLe : n ⊆ i := IsOrdinal.subset_iff.mpr ((IsOrdinal.mem_trichotomy n i).elim Or.inr
        (fun h => h.elim Or.inl (fun bad => (early bad).elim)))
      obtain ⟨j,hj,rfl⟩ := omega_after_cut hn hi nLe
      dsimp only
      unfold towerDegree towerCritical towerFactor
      rw [rest j hj]
      have law := after.2.2.2 j hj
      dsimp only at law
      rw [finiteTail_at cuts n hj,finiteTail_at names n hj,finiteTail_at cuts n (ω_succ_closed hj),
        finiteTail_at names n (ω_succ_closed hj),OpenTuring.OmegaInterpretation.add_succ n j hj] at law
      exact law

/-- Restrict every tower row to a fixed member of its reserve. The
resulting internally indexed maps can be composed on a single domain. -/
theorem restrict_tower_maps {levels rows X : V} (trX : IsTransitive X)
    (reserve : ∀ n ∈ (ω : V), let S := znth levels (towerDegree rows n)
      IsTransitive S ∧ X ∈ S ∧ CriticalFactor S (towerCritical rows n) (towerFactor rows n) ∧ value (towerFactor rows n) X = X) :
    ∃ maps, CarrierSystem X maps ∧
      ∀ n ∈ (ω : V), znth maps n = (towerFactor rows n) ↾ X ∧
        CodedElementary X (znth maps n) ∧
        (∀ a ∈ X, value (znth maps n) a = value (towerFactor rows n) a) ∧
        (∀ a ∈ X, ∀ b ∈ X, a ⊆ b ↔ value (znth maps n) a ⊆ value (znth maps n) b) ∧
        (∀ a ∈ X, ∀ b ∈ X, a ∩ b ∈ X → value (znth maps n) (a ∩ b) = value (znth maps n) a ∩ value (znth maps n) b) := by
  have d : ℒₛₑₜ-function₁[V] (fun n => (towerFactor rows n) ↾ X) := by unfold towerFactor; definability
  obtain ⟨maps,_,_,reads⟩ := sequence_of_natural_function _ d
  have fact (n : V) (hn : n ∈ (ω : V)) :=
    let r := reserve n hn
    fixed_carrier_factor r.1 r.2.1 r.2.2.1.2.1 r.2.2.1.2.2.1 r.2.2.2
  refine ⟨maps,⟨fun n hn => ?_,fun n hn => ?_⟩,fun n hn => ?_⟩
  · rw [reads n hn]
    exact (fact n hn).1
  · rw [reads n hn]
    exact (fact n hn).2.2.1
  · have r := reserve n hn
    have f := fact n hn
    refine ⟨reads n hn,?_⟩
    rw [reads n hn]
    exact ⟨fixed_carrier_coded r.1 trX r.2.1 r.2.2.1.2.1 r.2.2.1.2.2.1 r.2.2.2,
      f.2.1,f.2.2.2.1,f.2.2.2.2⟩

/-- Read the unchanged prefix on the stage below the backward chart
names. Its action on the carrier agrees with the inverse-system prefix. -/
theorem tower_prefix_chart {W C H orbit levels locks cuts names rows maps q n : V}
    (tower : SupportedTower W C H orbit levels locks cuts names rows)
    (seq : Seq levels) (len : lh levels = (ω : V))
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ ∀ j ∈ d, znth levels j ∈ znth levels d)
    (mapsSys : CarrierSystem C maps)
    (mapsRead : ∀ i ∈ (ω : V), znth maps i = (towerFactor rows i) ↾ C)
    (starts : znth names 0 = q) (namesIn : ∀ i ∈ (ω : V), znth names i ∈ znth levels 2)
    (chartFn : q ∈ (znth levels 1) ^ C) (onto : range q = znth levels 1)
    (hn : n ∈ (ω : V)) :
    let D := znth levels 1
    let X := znth levels 2
    let E := fun a b : V => a ∈ b
    ∀ (cD : C ∈ D) (trD : IsTransitive D) (cX : C ∈ X),
      (letI : Nonempty (Domain E X) := ⟨⟨C,cX⟩⟩; (Domain E X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) →
      ∃ (initial : Domain E D → Domain E D) (head : Domain E C → Domain E C) (prior : Domain E C → Domain E D),
        Elementary (domainMem D) initial ∧ initial ⟨C,cD⟩ = ⟨C,cD⟩ ∧ Function.Surjective prior ∧
        (∀ b, (head b).val = value (inversePrefix C maps n) b.val) ∧
        (∀ b, (head b).val = (initial ⟨b.val,trD.transitive C cD _ b.property⟩).val) ∧
        ∀ b, value q (head b).val = (initial (prior b)).val := by
  dsimp only
  intro cD trD cX full
  let D := znth levels (1 : V)
  let X := znth levels (2 : V)
  have two : (2 : V) ∈ (ω : V) := ofNat_mem_ω 2
  have before : (1 : V) ∈ (2 : V) := mem_succ_self (1 : V)
  have dX : D ∈ X := (geometry 2 two).2.2.2 1 before
  have trX : IsTransitive X := (geometry 2 two).1
  have facts (i : V) (hi : i ∈ (ω : V)) :=
    let a := tower.2.2.2 i hi
    geometry _ a.1
  have fixes (i : V) (hi : i ∈ (ω : V)) (j : V) (hj : j ∈ towerDegree rows i) :
      value (towerFactor rows i) (znth levels j) = znth levels j := by
    apply (tower.2.2.2 i hi).2.2.2.1.2.2.2.1
    rw [(facts i hi).2.2.1]
    have ht := (IsOrdinal.ω (V := V)).toIsTransitive.transitive _
      (tower.2.2.2 i hi).1 _ hj
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨seq.znth (len.symm ▸ ht),hj⟩)
  have xS (i : V) (hi : i ∈ (ω : V)) : X ∈ znth levels (towerDegree rows i) :=
    (facts i hi).2.2.2 2 (tower.2.2.2 i hi).2.1
  obtain ⟨extensions,sys,read⟩ := restrict_tower_maps (levels := levels) (rows := rows) trX fun i hi =>
    ⟨(facts i hi).1,xS i hi,(tower.2.2.2 i hi).2.2.1,fixes i hi 2 (tower.2.2.2 i hi).2.1⟩
  have restrict (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ C) : value (znth maps i) x = value (towerFactor rows i) x := by
    rw [mapsRead i hi]
    have a := tower.2.2.2 i hi
    have factor := a.2.2.1
    exact (fixed_carrier_factor (facts i hi).1 (facts i hi).2.1 factor.2.1 factor.2.2.1 a.2.2.2.1.2.1).2.1 x hx
  have cSub := trX.transitive C cX
  have agree (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ C) :
      value (znth extensions i) x = value (znth maps i) x :=
    ((read i hi).2.2.1 x (cSub x hx)).trans (restrict i hi x hx).symm
  obtain ⟨j,head,prior,elem,fix,onto',readHead,action,naturality⟩ := prefix_chart trX trD cD dX full sys
    (fun i hi => (read i hi).2.1)
    (fun i hi => ((read i hi).2.2.1 D dX).trans (fixes i hi 1
      ((IsOrdinal.nat (tower.2.2.2 i hi).1).toIsTransitive.transitive 2 (tower.2.2.2 i hi).2.1 1 before)))
    (fun i hi => ((read i hi).2.2.1 C cX).trans (tower.2.2.2 i hi).2.2.2.1.2.1)
    chartFn onto starts namesIn (fun i hi => ((read i hi).2.2.1 _ (namesIn _ (ω_succ_closed hi))).trans
      (tower.2.2.2 i hi).2.2.2.2.2.2) hn
  exact ⟨j,head,prior,elem,fix,onto',fun b => (readHead b).trans (prefix_restrict_agrees cSub sys mapsSys agree n hn _ b.property),
    action,naturality⟩

/-- The stage-independent data of a stabilized tower, retained for
comparison with other refinements of the same support. -/
structure TowerEvaluation (W C D rows maps J f rankCuts : V) : Prop where
  map : f ∈ C ^ (℘ D)
  readsMap : ∀ n ∈ (ω : V), znth maps n = (towerFactor rows n) ↾ C
  system : CarrierSystem C maps
  substep : ∀ n ∈ (ω : V), ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ↔ value (znth maps n) a ⊆ value (znth maps n) b
  interstep : ∀ n ∈ (ω : V), ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C →
    value (znth maps n) (a ∩ b) = value (znth maps n) a ∩ value (znth maps n) b
  lower : J ∈ W ^ D
  stable : ∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue C maps x y
  cutIn : ∀ n ∈ (ω : V), znth rankCuts n ∈ D
  cutCover : ∀ x ∈ D, ∃ n ∈ (ω : V), x ⊆ znth rankCuts n
  cutSubsets : ∀ n ∈ (ω : V), ∀ x ⊆ znth rankCuts n, x ∈ D
  cutFixed : ∀ n ∈ (ω : V), ∀ i ∈ (ω : V), n ⊆ i →
    ∀ x ⊆ znth rankCuts n, value (znth maps i) x = x
  valueOf : ∀ x ∈ ℘ D, value f x = carrierLift W J x

/-- Stabilizing the rows of a supported tower produces a member of the
forcing family in the original model. -/
theorem tower_graph_exists {W C H orbit levels locks cuts names rows : V}
    (height δ : Ordinal V) (rank : W = cumulativeLevel height.val)
    (power : C = ℘ W) (less : δ ≤ height)
    (seq : Seq cuts) (len : lh cuts = (ω : V)) (cofinal : δ.val = ⋃ˢ range cuts)
    (small : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val)
    (stages : ∀ d ∈ (ω : V), (2 : V) ∈ d → IsTransitive (znth levels d) ∧ C ∈ znth levels d)
    (tower : SupportedTower W C H orbit levels locks cuts names rows) {rankCuts : V}
    (rankRead : ∀ n ∈ (ω : V), znth rankCuts n = cumulativeLevel (znth cuts n)) :
    let D := cumulativeLevel δ.val
    ∃ f maps J, TowerEvaluation W C D rows maps J f rankCuts := by
  let D := cumulativeLevel δ.val
  have wd : W ⊆ C := by
    rw [power]
    intro x hx
    exact mem_power_iff.mpr ((rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height : IsTransitive W).transitive x hx)
  have trC : IsTransitive C := by
    rw [power]
    have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
    exact ⟨fun a ha b hb => mem_power_iff.mpr (trW.transitive b ((mem_power_iff.mp ha) b hb))⟩
  obtain ⟨maps,sys,comparison⟩ := restrict_tower_maps (levels := levels) (rows := rows) trC (fun n hn => by
    obtain ⟨time,enough,factor,action,_⟩ := tower.2.2.2 n hn
    obtain ⟨tr,cIn⟩ := stages _ time enough
    exact ⟨tr,cIn,factor,action.2.1⟩)
  have reads (n : V) (hn : n ∈ (ω : V)) := (comparison n hn).1
  have cutOrd (n : V) (hn : n ∈ (ω : V)) : IsOrdinal (znth cuts n) := δ.ordinal.of_mem (small n hn)
  have grow (n : V) (hn : n ∈ (ω : V)) : znth cuts n ∈ znth cuts (SetTheory.succ n) :=
    (tower.2.2.2 n hn).2.2.2.2.2.1 _ (tower.2.2.2 n hn).2.2.2.2.1
  have fix (n : V) (hn : n ∈ (ω : V)) (i : V) (hi : i ∈ (ω : V)) (ni : n ⊆ i)
      (a : V) (bounded : a ⊆ cumulativeLevel (znth cuts n)) : value (znth maps i) a = a := by
    have aW : a ∈ W := rank.symm ▸ (mem_cumulativeLevel height).mpr ⟨_,less _ (small n hn),bounded⟩
    obtain ⟨_,_,factor,_,below,_,_⟩ := tower.2.2.2 i hi
    have cutLe := cut_monotone cutOrd grow hn i hi ni
    have alt : znth cuts n ∈ towerCritical rows i := by
      letI : IsOrdinal (znth cuts n) := cutOrd n hn
      letI : IsOrdinal (znth cuts i) := cutOrd i hi
      exact (IsOrdinal.subset_iff.mp cutLe).elim (fun e => e.symm ▸ below)
        (fun strict => factor.1.toIsTransitive.transitive _ below _ strict)
    exact ((comparison i hi).2.2.1 a (wd a aW)).trans (factor.fixes_bounded_subsets alt bounded)
  have into (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ W) : value (znth maps i) x ∈ W := by
    rw [(comparison i hi).2.2.1 x (wd x hx)]
    exact (tower.2.2.2 i hi).2.2.2.1.2.2.2.2.1 x hx
  have coverW : cumulativeLevel height.val ⊆ C := by rw [← rank]; exact wd
  have intoW (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ cumulativeLevel height.val) :
      value (znth maps i) x ∈ cumulativeLevel height.val := by
    rw [← rank] at hx ⊢
    exact into i hi x hx
  obtain ⟨J,jFn,jRead,_,cutIn,cutCover,cutSubsets⟩ := supported_inverse_graph height δ less sys coverW seq len cofinal small intoW fix
  rw [← rank] at jFn
  let d := carrierLift_definable W
  let f := parameterGraph (carrierLift W) d (℘ D) J
  have fn : f ∈ C ^ (℘ D) := by
    apply parameterGraph_function (carrierLift W) d
    intro x hx
    rw [power,mem_power_iff]
    exact fun y hy => ((lift_reads W J x y).mp hy).1
  letI := IsFunction.of_mem fn
  refine ⟨f,maps,J,fn,reads,sys,(fun n hn => (comparison n hn).2.2.2.1),
    (fun n hn => (comparison n hn).2.2.2.2),jFn,jRead,?_,?_,?_,?_,?_⟩
  · intro n hn
    rw [rankRead n hn]
    exact cutIn n hn
  · intro x hx
    obtain ⟨n,hn,hx'⟩ := cutCover x hx
    exact ⟨n,hn,(rankRead n hn).symm ▸ hx'⟩
  · intro n hn x hx
    exact cutSubsets n hn x (rankRead n hn ▸ hx)
  · intro n hn i hi ni x hx
    exact fix n hn i hi ni x (rankRead n hn ▸ hx)
  · intro x hx
    exact value_of_entry ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨hx,rfl⟩)

/-- A tower's stabilized rank cuts cover the complete upper lower rank.
The continuity premise is derived in the actual reserve of each row. -/
theorem tower_limit_cofinal {W C H orbit levels locks cuts names rows maps J : V}
    (height δ : Ordinal V) (high : height.val = H) (rank : W = cumulativeLevel height.val)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed height) (power : C = ℘ W)
    (nat : (ω : V) ⊆ W)
    (ordCut : ∀ n ∈ (ω : V), znth cuts n ∈ δ.val) (less : δ ≤ height)
    (tower : SupportedTower W C H orbit levels locks cuts names rows)
    (rowModel : ∀ d ∈ (ω : V), (2 : V) ∈ d →
      let S := znth levels d
      IsTransitive S ∧ C ∈ S ∧ H ∈ S ∧ (ω : V) ∈ S ∧
      (∀ om : (ω : V) ∈ S, letI : Nonempty (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) S) := ⟨⟨ω,om⟩⟩
        (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙))
    (mapsRead : ∀ i ∈ (ω : V), znth maps i = (towerFactor rows i) ↾ C)
    (jFn : J ∈ W ^ cumulativeLevel δ.val)
    (jRead : ∀ x ∈ cumulativeLevel δ.val, ∀ y,
      (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue C maps x y) :
    ∀ y ∈ W, ∃ n ∈ (ω : V), y ∈ value J (cumulativeLevel (znth cuts n)) ∧ y ⊆ value J (cumulativeLevel (znth cuts n)) := by
  have trW : IsTransitive W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height
  have inC (x : V) (hx : x ∈ W) : x ∈ C := power.symm ▸ mem_power_iff.mpr (trW.transitive x hx)
  have hIn (x : V) (hx : x ∈ height.val) : x ∈ C := inC x (rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level height x hx)
  have rW (x : V) (hx : x ∈ height.val) : cumulativeLevel x ∈ W :=
    rank.symm ▸ (mem_cumulativeLevel height).mpr ⟨x,hx,subset_refl _⟩
  have row (n : V) (hn : n ∈ (ω : V)) :=
    let a := tower.2.2.2 n hn
    rowModel _ a.1 a.2.1
  have reads (n : V) (hn : n ∈ (ω : V)) :
      let a := tower.2.2.2 n hn
      let f := znth maps n
      f ∈ C ^ C ∧ (∀ x ∈ C, value f x = value (towerFactor rows n) x) ∧
      (∀ x ∈ C, ∀ y ∈ C, (x = y ↔ value f x = value f y) ∧ (x ∈ y ↔ value f x ∈ value f y)) := by
    have a := tower.2.2.2 n hn
    have f := a.2.2.1
    dsimp only
    rw [mapsRead n hn]
    have fixed := fixed_carrier_factor (row n hn).1 (row n hn).2.1 f.2.1 f.2.2.1 a.2.2.2.1.2.1
    exact ⟨fixed.1,fixed.2.1,fixed.2.2.1⟩
  have sys : CarrierSystem C maps := ⟨fun i hi => (reads i hi).1,fun i hi => (reads i hi).2.2⟩
  have cSmall (i : V) (hi : i ∈ (ω : V)) : znth cuts i ∈ height.val := less _ (ordCut i hi)
  have co (i : V) (hi : i ∈ (ω : V)) : IsOrdinal (znth cuts i) := δ.ordinal.of_mem (ordCut i hi)
  have rise (i : V) (hi : i ∈ (ω : V)) : znth cuts i ∈ znth cuts (SetTheory.succ i) :=
    (tower.2.2.2 i hi).2.2.2.2.2.1 _ (tower.2.2.2 i hi).2.2.2.2.1
  have fix (n : V) (hn : n ∈ (ω : V)) (i : V) (hi : i ∈ (ω : V)) (le : n ⊆ i) :
      value (znth maps i) (cumulativeLevel (znth cuts n)) = cumulativeLevel (znth cuts n) := by
    have f := (tower.2.2.2 i hi).2.2.1
    have nLe := cut_monotone co rise hn i hi le
    have below := (tower.2.2.2 i hi).2.2.2.2.1
    letI : IsOrdinal (znth cuts n) := co n hn
    letI : IsOrdinal (znth cuts i) := co i hi
    have low : znth cuts n ∈ towerCritical rows i :=
      (IsOrdinal.subset_iff.mp nLe).elim (fun e => e.symm ▸ below)
        (fun e => f.1.toIsTransitive.transitive _ below _ e)
    exact ((reads i hi).2.1 _ (inC _ (rW _ (cSmall n hn)))).trans (f.fixes_bounded_subsets low (subset_refl _))
  have ordinalAction (i : V) (hi : i ∈ (ω : V)) (u : V) (hu : u ∈ height.val) :
      value (znth maps i) u ∈ height.val ∧ u ⊆ value (znth maps i) u ∧
      (towerCritical rows i ⊆ u → u ∈ value (znth maps i) u) ∧
      value (znth maps i) (cumulativeLevel u) = cumulativeLevel (value (znth maps i) u) := by
    rw [(reads i hi).2.1 u (hIn u hu),(reads i hi).2.1 _ (inC _ (rW u hu)),high]
    exact (tower.2.2.2 i hi).2.2.2.1.2.2.2.2.2.2.1 u (high ▸ hu)
  have continuous (i : V) (hi : i ∈ (ω : V)) (f : V) (ff : f ∈ height.val ^ (ω : V))
      (below : ⋃ˢ range f ∈ height.val) (y : V) (hy : y ∈ value (znth maps i) (⋃ˢ range f)) :
      ∃ z ∈ range f, y ∈ value (znth maps i) z := by
    have p : f ∈ C := by
      rw [power,mem_power_iff]
      intro e he
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ff _ he)
      rw [rank]
      exact pair_at_limit height closed (rank ▸ nat u hu) (OpenTuring.SetTheory.Rank.ordinal_subset_level height v hv)
    have a := row i hi
    have factor := (tower.2.2.2 i hi).2.2.1
    rw [(reads i hi).2.1 _ (hIn _ below)] at hy
    have ff' : f ∈ H ^ (ω : V) := high ▸ ff
    obtain ⟨z,hz,hit⟩ := factor_omega_continuity a.1 a.2.2.2.1 (a.2.2.2.2 a.2.2.2.1) factor.2.1 factor.2.2.1
      (a.1.transitive C a.2.1 f p) a.2.2.1 ff' y hy
    exact ⟨z,hz,((reads i hi).2.1 z (hIn z (range_subset_of_mem_function ff z hz))).symm ▸ hit⟩
  have narrowed : J ∈ C ^ cumulativeLevel δ.val := mem_function_of_mem_function_of_subset jFn inC
  have output := inverse_rank_cuts_cofinal height sys hIn (fun u hu => inC _ (rW u hu)) cSmall
    (fun i hi u hu => (ordinalAction i hi u hu).1) (fun i hi u hu => (ordinalAction i hi u hu).2.1)
    (fun i hi u hu le => (ordinalAction i hi u hu).2.2.1 (subset_trans (tower.2.2.2 i hi).2.2.2.2.2.1 le))
    continuous (fun i hi u hu => (ordinalAction i hi u hu).2.2.2)
    narrowed jRead (fun n hn => (mem_cumulativeLevel δ).mpr ⟨_,ordCut n hn,subset_refl _⟩) fix
  intro y hy
  exact output y (rank ▸ hy)

/-- A tower row acts on the next lower reserve and on its finite lock.
Its restrictions provide all the local data used by the root selection. -/
theorem supported_row_reserve {W C H orbit levels locks cuts names rows : V}
    (tower : SupportedTower W C H orbit levels locks cuts names rows)
    (seq : Seq levels) (len : lh levels = (ω : V))
    (Cw : W ∈ C) (Ch : H ∈ C) (Co : orbit ∈ C) (small : (ω : V) ∈ C)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    {n d : V} (hn : n ∈ (ω : V)) (hd : d ∈ (ω : V))
    (pred : towerDegree rows n = SetTheory.succ d) :
    let S := znth levels (SetTheory.succ d)
    let D := znth levels d
    let g := towerFactor rows n
    let c := towerCritical rows n
    let lock := znth locks d
    ∀ (om : (ω : V) ∈ S),
      (letI : Nonempty (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) S) := ⟨⟨ω,om⟩⟩;
        (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) →
      CriticalFactor S c g ∧ D ∈ S ∧ value g D = D ∧ IsTransitive D ∧
      lock ∈ S ∧ value g lock = lock ∧ lock ⊆ D ∧
      W ∈ D ∧ C ∈ D ∧ H ∈ D ∧ orbit ∈ S ∧ FactorAction (value g) W C H orbit lock c ∧
      ∃ q ∈ S, q ∈ D ^ C ∧ range q = D := by
  dsimp only
  let S := znth levels (SetTheory.succ d)
  let D := znth levels d
  let g := towerFactor rows n
  let c := towerCritical rows n
  let lock := znth locks d
  have succD := ω_succ_closed hd
  obtain ⟨tr,cS,hLockS,ds,_⟩ := geometry _ succD
  obtain ⟨td,cD,hLock,olders,q,qS,qFn,qOnto⟩ := geometry d hd
  have ds' : D ∈ S := ds _ (mem_succ_self d)
  have ωS := tr.transitive C cS _ small
  have old := tower.2.2.2 n hn
  dsimp only at old
  rw [pred] at old
  obtain ⟨_,_,factor,action,_,_,_⟩ := old
  have before : SetTheory.succ d ⊆ lh levels := by
    rw [len]
    exact (IsOrdinal.ω (V := V)).toIsTransitive.transitive _ succD
  have freezes (j : V) (hj : j ∈ SetTheory.succ d) : value g (znth levels j) = znth levels j := by
    apply action.2.2.2.1
    rw [hLockS]
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨seq.znth (before _ hj),hj⟩)
  have lockFixes (x : V) (hx : x ∈ lock) : value g x = x := by
    change x ∈ znth locks d at hx
    rw [hLock] at hx
    obtain ⟨j,e⟩ := mem_range_iff.mp hx
    obtain ⟨entry,early⟩ := kpair_mem_restrict_iff.mp e
    rw [← seq.znth_eq_of_mem entry]
    exact freezes j (mem_succ_iff.mpr (.inr early))
  intro _ full
  have dsdom : d ⊆ lh levels := fun x hx => before x (mem_succ_iff.mpr (.inr hx))
  have lockData := freeze_stage_prefix tr ωS full factor.2.1 factor.2.2.1 ds' seq hd dsdom olders
    (fun j hj => freezes j (mem_succ_iff.mpr (.inr hj)))
  have lockIn : lock ∈ S := by rw [show lock = range (levels ↾ d) from hLock]; exact lockData.1
  have lockFixed : value g lock = lock := by rw [show lock = range (levels ↾ d) from hLock]; exact lockData.2.1
  have lockSmall : lock ⊆ D := by rw [show lock = range (levels ↾ d) from hLock]; exact lockData.2.2.1
  exact ⟨factor,ds',freezes _ (mem_succ_self d),td,lockIn,lockFixed,lockSmall,
    td.transitive C cD W Cw,cD,td.transitive C cD H Ch,tr.transitive C cS orbit Co,
    ⟨action.1,action.2.1,action.2.2.1,lockFixes,action.2.2.2.2⟩,q,qS,qFn,qOnto⟩

set_option maxHeartbeats 600000 in
/-- Refine the selected tail at one less degree while keeping its support
and chart names. The next chart name is one of the row's prescribed tests. -/
theorem refine_supported_tower {T W C H orbit levels locks cuts names rows degrees tests X b : V}
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) (tower : SupportedTower W C H orbit levels locks cuts names rows)
    (seq : Seq levels) (len : lh levels = (ω : V))
    (Cw : W ∈ C) (Ch : H ∈ C) (Co : orbit ∈ C) (ωC : (ω : V) ∈ C)
    (Xeq : X = znth levels 2) (bX : b ∈ X)
    (hOrd : IsOrdinal H) (closed : OpenTuring.SetTheory.Rank.SuccClosed hOrd.toOrdinal)
    (rank : W = cumulativeLevel H) (power : C = ℘ W)
    (values : ∀ i ∈ (ω : V), znth orbit i ∈ H)
    (cutIn : ∀ i ∈ (ω : V), znth cuts i ∈ H)
    (geometry : ∀ d ∈ (ω : V), IsTransitive (znth levels d) ∧ C ∈ znth levels d ∧
      znth locks d = range (levels ↾ d) ∧ (∀ j ∈ d, znth levels j ∈ znth levels d) ∧
      ∃ q ∈ znth levels (SetTheory.succ d), q ∈ (znth levels d) ^ C ∧ range q = znth levels d)
    (upper : ∀ d ∈ (ω : V), znth levels d ⊆ T)
    (full : ∀ d ∈ (ω : V), (2 : V) ∈ d → ∀ om : (ω : V) ∈ znth levels d,
      letI : Nonempty (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) (znth levels d)) := ⟨⟨ω,om⟩⟩
      (OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun x y : V => x ∈ y) (znth levels d))↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (lower : ∀ n ∈ (ω : V), znth degrees n ∈ (ω : V) ∧ (2 : V) ∈ znth degrees n ∧
      towerDegree rows n = SetTheory.succ (znth degrees n))
    (test : ∀ n ∈ (ω : V), znth tests n ∈ znth levels (znth degrees n) ∧ Seq (znth tests n) ∧
      (1 : V) ∈ lh (znth tests n) ∧ znth (znth tests n) 1 = znth names (SetTheory.succ n)) :
    ∃ refined past, SupportedTower W C H orbit levels locks cuts names refined ∧ znth past 0 = b ∧
      ∀ n ∈ (ω : V), towerDegree refined n = znth degrees n ∧ znth past n ∈ X ∧ value (towerFactor refined n) (znth past (SetTheory.succ n)) = znth past n ∧
      (∀ i ∈ (ω : V), i ∈ lh (znth tests n) →
        value (towerFactor refined n) (znth (znth tests n) i) = value (towerFactor rows n) (znth (znth tests n) i)) := by
  have sd : ℒₛₑₜ-function₁[V] (fun n => znth levels (SetTheory.succ (znth degrees n))) := by definability
  have gd : ℒₛₑₜ-function₁[V] (towerFactor rows) := by unfold towerFactor; definability
  have cd : ℒₛₑₜ-function₁[V] (towerCritical rows) := by unfold towerCritical; definability
  have dd : ℒₛₑₜ-function₁[V] (fun n => znth levels (znth degrees n)) := by definability
  have ld : ℒₛₑₜ-function₁[V] (fun n => znth locks (znth degrees n)) := by definability
  obtain ⟨sources,_,_,sourceAt⟩ := sequence_of_natural_function _ sd
  obtain ⟨graphs,_,_,graphAt⟩ := sequence_of_natural_function _ gd
  obtain ⟨caps,_,_,capAt⟩ := sequence_of_natural_function _ cd
  obtain ⟨targets,_,_,targetAt⟩ := sequence_of_natural_function _ dd
  obtain ⟨locks',_,_,lockAt⟩ := sequence_of_natural_function _ ld
  have three (n : V) (hn : n ∈ (ω : V)) : (2 : V) ∈ SetTheory.succ (znth degrees n) :=
    mem_succ_iff.mpr (.inr (lower n hn).2.1)
  have critOrd (n : V) (hn : n ∈ (ω : V)) : IsOrdinal (towerCritical rows n) :=
    (tower.2.2.2 n hn).2.2.1.1
  have capMono (n : V) (hn : n ∈ (ω : V)) : znth caps n ⊆ znth caps (SetTheory.succ n) := by
    rw [capAt n hn,capAt _ (ω_succ_closed hn)]
    exact subset_trans (tower.2.2.2 n hn).2.2.2.2.2.1
      ((critOrd _ (ω_succ_closed hn)).toIsTransitive.transitive _ (tower.2.2.2 _ (ω_succ_closed hn)).2.2.2.2.1)
  have critBelow (n : V) (hn : n ∈ (ω : V)) : towerCritical rows n ∈ H := by
    let target := (hOrd.of_mem (cutIn _ (ω_succ_closed hn))).toOrdinal
    have h : (critOrd n hn).toOrdinal ≤ target := (tower.2.2.2 n hn).2.2.2.2.2.1
    exact lt_of_le_of_lt h (show target < hOrd.toOrdinal from cutIn _ (ω_succ_closed hn))
  obtain ⟨out,past,start,read⟩ := refine_reserve_tail
    (T := T) (oldStages := sources) (oldRows := graphs) (caps := caps) (stages := targets) (locks := locks')
    (bounds := cuts) (tests := tests) dc hOrd closed rank power values bX capMono
    (fun n hn => by rw [capAt n hn]; exact (tower.2.2.2 n hn).2.2.2.2.1)
    (fun n hn => by
      dsimp only
      rw [sourceAt n hn,graphAt n hn,capAt n hn,targetAt n hn,lockAt n hn]
      let d := znth degrees n
      obtain ⟨hd,degrees2,pred⟩ := lower n hn
      have ht := ω_succ_closed hd
      have tr := (geometry _ ht).1
      have ws := tr.transitive C (geometry _ ht).2.1 _ ωC
      have localZF := full _ ht (three n hn) ws
      have ready := supported_row_reserve tower seq len Cw Ch Co ωC geometry hn hd pred ws localZF
      obtain ⟨factor,dS,dFix,td,lS,lFix,lIn,wIn,cIn,hIn,orbitS,action,chart,qS,fn,onto⟩ := ready
      have xLock : X ∈ znth locks d := by
        rw [Xeq,(geometry d hd).2.2.1]
        have h : d ⊆ lh levels := by
          rw [len]; exact (IsOrdinal.ω (V := V)).toIsTransitive.transitive _ hd
        exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨seq.znth (h _ degrees2),degrees2⟩)
      exact ⟨tr,ws,localZF,upper _ ht,factor,critBelow n hn,orbitS,dS,dFix,td,lS,lFix,lIn,xLock,wIn,cIn,hIn,
        (test n hn).1,(test n hn).2.1,action,chart,qS,fn,onto⟩)
  have ed : ℒₛₑₜ-function₁[V] (fun n => (⟨znth degrees n,znth out n⟩ₖ : V)) :=
    DefinableFunction₂.comp (F := fun x y => (⟨x,y⟩ₖ : V))
      (DefinableFunction₂.comp (F := znth) (DefinableFunction.const degrees) (DefinableFunction.projection 0))
      (DefinableFunction₂.comp (F := znth) (DefinableFunction.const out) (DefinableFunction.projection 0))
  obtain ⟨refined,rs,rl,entries⟩ := sequence_of_natural_function _ ed
  have rd (n : V) (hn : n ∈ (ω : V)) : towerDegree refined n = znth degrees n := by
    simp only [towerDegree,entries n hn,kpair.π₁_kpair]
  have rc (n : V) (hn : n ∈ (ω : V)) : towerCritical refined n = kpair.π₁ (znth out n) := by
    simp only [towerCritical,entries n hn,kpair.π₂_kpair]
  have rf (n : V) (hn : n ∈ (ω : V)) : towerFactor refined n = kpair.π₂ (znth out n) := by
    simp only [towerFactor,entries n hn,kpair.π₂_kpair]
  have laws (n : V) (hn : n ∈ (ω : V)) := read n hn
  have atRow (n : V) (hn : n ∈ (ω : V)) :
      TailRootRow W C H orbit (znth locks (znth degrees n)) (znth levels (znth degrees n))
        (towerFactor rows n) (towerCritical rows n) (znth cuts n) (znth tests n)
        (towerCritical refined n) (towerFactor refined n) := by
    simpa only [targetAt n hn,graphAt n hn,capAt n hn,lockAt n hn,rc n hn,rf n hn] using (laws n hn).1
  refine ⟨refined,past,⟨rs,rl,?_,?_⟩,start,?_⟩
  · intro a ha
    obtain ⟨n,hn,hn'⟩ := tower.2.2.1 _ (ω_succ_closed ha)
    refine ⟨n,hn,fun i hi ni => ?_⟩
    have atI := hn' i hi ni
    rw [(lower i hi).2.2] at atI
    rw [rd i hi]
    rcases mem_succ_iff.mp atI with eq | hc
    · rw [← eq]; exact mem_succ_self a
    · exact (IsOrdinal.nat (lower i hi).1).toIsTransitive.transitive _ hc _ (mem_succ_self a)
  · intro n hn
    have a := atRow n hn
    have keep := a.2.2.2.2.2.2 (1 : V) (ofNat_mem_ω 1) (test n hn).2.2.1
    rw [(test n hn).2.2.2,(tower.2.2.2 n hn).2.2.2.2.2.2] at keep
    dsimp only
    rw [rd n hn]
    exact ⟨(lower n hn).1,(lower n hn).2.1,a.2.2.1,a.2.2.2.2.2.1,a.2.1,
      subset_trans ((critOrd n hn).toIsTransitive.transitive _ a.1) (tower.2.2.2 n hn).2.2.2.2.2.1,keep⟩
  · intro n hn
    exact ⟨rd n hn,(laws n hn).2.1,by rw [rf n hn]; exact (laws n hn).2.2.1,(atRow n hn).2.2.2.2.2.2⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
