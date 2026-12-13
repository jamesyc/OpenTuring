module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Classes.Coded.HullMaps
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FrozenTests
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Prescriptions
public import OpenTuring.Theory.I0.Iteration.InverseReflection.RootChoice
public import OpenTuring.Theory.I0.Iteration.InverseReflection.StageGeometry

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair)

open OpenTuring.SetTheory.Graphs (pair_components_in)
attribute [local instance] stageSetStructure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem stage_reads_slot {D g s i : V} (tr : IsTransitive D) (omegaD : (ω : V) ∈ D)
    (full : letI : Nonempty (Domain (fun a b : V => a ∈ b) D) := ⟨⟨ω,omegaD⟩⟩;
      (Domain (fun a b : V => a ∈ b) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (fn : g ∈ D ^ D) (coded : CodedElementary D g)
    (sIn : s ∈ D) (hi : i ∈ (ω : V)) :
    value g (znth s i) = znth (value g s) i := by
  let P (x : V) := x ∈ D
  letI : TransitiveClass P := ⟨fun a b => tr.transitive _ a _ b,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨s,sIn⟩⟩
  letI : TransitiveClass.ContainsOmega P := ⟨omegaD⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let a : Subtype P := ⟨s,sIn⟩
  let t : Subtype P := ⟨i,tr.transitive _ omegaD _ hi⟩
  obtain ⟨j,graph,elem⟩ := coded.decoded_elementary
  have atVal (x : Subtype P) : (j x).val = value g x.val :=
    (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn x.property))
  have fixed : (j t).val = i := (graph.at_iff t i).mp (fixes_natural_ordinals tr coded i hi t.property)
  have mapped : j (znth a t) = znth (j a) (j t) := SetTheoryMap.preservesFunction elem znth.defined ![a,t]
  calc
    value g (znth s i) = value g (znth a t).val := congrArg (value g) (class_znth_val a t).symm
    _ = (j (znth a t)).val := (atVal _).symm
    _ = (znth (j a) (j t)).val := congrArg Subtype.val mapped
    _ = znth (value g s) i := (class_znth_val (j a) (j t)).trans (congrArg₂ znth (atVal a) fixed)

/-- Reserve factors are continuous on the supremum of any internal
ω-sequence that belongs to the reserve. -/
theorem factor_omega_continuity {S k f h : V} (tr : IsTransitive S) (omegaS : (ω : V) ∈ S)
    (full : letI : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨ω,omegaS⟩⟩;
      (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (fn : k ∈ S ^ S)
    (coded : CodedElementary S k) (fS : f ∈ S) (hS : h ∈ S) (seq : f ∈ h ^ (ω : V)) :
    ∀ y ∈ value k (⋃ˢ range f), ∃ z ∈ range f, y ∈ value k z := by
  let P (x : V) := x ∈ S
  letI : TransitiveClass P := ⟨fun a b => tr.transitive _ a _ b,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨f,fS⟩⟩
  letI : TransitiveClass.ContainsOmega P := ⟨omegaS⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let a : Subtype P := ⟨f,fS⟩
  let b : Subtype P := ⟨h,hS⟩
  obtain ⟨j,graph,elem⟩ := coded.decoded_elementary
  have atVal (x : Subtype P) : (j x).val = value k x.val :=
    (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn x.property))
  have omega := TransitiveClass.omega_val (P := P) omegaS
  have ωfix : j (ω : Subtype P) = (ω : Subtype P) :=
    SetTheoryMap.preservesFunction elem ω.defined (![] : Fin 0 → Subtype P)
  have initial : a ∈ b ^ (ω : Subtype P) := (class_function_iff _ _ _).mpr (omega.symm ▸ seq)
  have image : j a ∈ j b ^ (ω : Subtype P) := by
    have moved := (SetTheoryMap.relation elem OpenTuring.SetTheory.Graphs.functionGraph_defines ![a,b,(ω : Subtype P)]).mp initial
    change j a ∈ j b ^ (j (ω : Subtype P)) at moved
    rwa [ωfix] at moved
  have extFn : value k f ∈ (j b).val ^ (ω : V) := by
    rw [← atVal a,← omega]
    exact (class_function_iff _ _ _).mp image
  have imageUnion :
      value k (⋃ˢ range f) = ⋃ˢ range (value k f) := by
    have unionEq : j (⋃ˢ range a) = ⋃ˢ (j (range a)) :=
      SetTheoryMap.preservesFunction elem sUnion.defined ![range a]
    have rangeEq : j (range a) = range (j a) := SetTheoryMap.preservesFunction elem range.defined ![a]
    rw [rangeEq] at unionEq
    have readUnion (x : Subtype P) : (⋃ˢ range x).val = ⋃ˢ range x.val :=
      (class_sUnion_val (range x)).trans (congrArg sUnion (class_range_val x))
    calc
      value k (⋃ˢ range f) = value k (⋃ˢ range a).val := congrArg (value k) (readUnion a).symm
      _ = (j (⋃ˢ range a)).val := (atVal _).symm
      _ = (⋃ˢ range (j a)).val := congrArg Subtype.val unionEq
      _ = ⋃ˢ range (value k f) := (readUnion (j a)).trans (congrArg (fun x => ⋃ˢ range x) (atVal a))
  intro y hy
  obtain ⟨r,hr,yr⟩ := mem_sUnion_iff.mp (imageUnion ▸ hy)
  obtain ⟨i,ei⟩ := mem_range_iff.mp hr
  have hi := (mem_of_mem_functions extFn ei).1
  have sq : Seq f := ⟨IsFunction.of_mem seq,ω,domain_eq_of_mem_function seq,inferInstance⟩
  have imSq : Seq (value k f) := ⟨IsFunction.of_mem extFn,ω,domain_eq_of_mem_function extFn,inferInstance⟩
  have oldEntry := sq.znth ((sq.lh_eq_of (domain_eq_of_mem_function seq)).symm ▸ hi)
  exact ⟨_,mem_range_of_kpair_mem oldEntry,
    ((stage_reads_slot tr omegaS full fn coded fS hi).trans (imSq.znth_eq_of_mem ei)).symm ▸ yr⟩

/-- A reserve factor fixing each member of an internally finite
list also fixes its range. This allows locks to be finite lists of
earlier stage domains without recursively listing the locks themselves. -/
theorem factor_fixes_finite_range {S k f : V} (tr : IsTransitive S) (omegaS : (ω : V) ∈ S)
    (full : letI : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨ω,omegaS⟩⟩;
      (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (fn : k ∈ S ^ S) (coded : CodedElementary S k) (fS : f ∈ S)
    (seq : Seq f) (finite : lh f ∈ (ω : V)) (fix : ∀ x ∈ range f, value k x = x) :
    value k (range f) = range f := by
  let P (x : V) := x ∈ S
  letI : TransitiveClass P := ⟨fun a b => tr.transitive _ a _ b,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨f,fS⟩⟩
  letI : TransitiveClass.ContainsOmega P := ⟨omegaS⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let a : Subtype P := ⟨f,fS⟩
  obtain ⟨j,graph,elem⟩ := coded.decoded_elementary
  have val (x : Subtype P) : (j x).val = value k x.val :=
    (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn x.property))
  have omega := TransitiveClass.omega_val (P := P) omegaS
  have nat (i : Subtype P) (hi : i ∈ (ω : Subtype P)) : j i = i :=
    Subtype.ext ((graph.at_iff i i.val).mp (fixes_natural_ordinals tr coded i.val
      (omega ▸ (show i.val ∈ (ω : Subtype P).val from hi)) i.property))
  have sa : Seq a := (class_seq_iff a).mpr seq
  have la : lh a ∈ (ω : Subtype P) := by
    change (lh a).val ∈ (ω : Subtype P).val
    rw [class_lh_val,omega]
    exact finite
  obtain ⟨sj,len,slots⟩ := map_finite_tuple elem nat sa la
  have same : j a = a := by
    apply sj.lh_ext sa len
    intro i x y ex ey
    have hi := sa.lt_lh_of_mem ey
    have hval : (znth a i).val ∈ range f := by
      rw [← class_range_val a]
      exact (show znth a i ∈ range a from mem_range_of_kpair_mem (sa.znth hi))
    have eq := (slots i hi).trans (Subtype.ext ((val (znth a i)).trans (fix _ hval)))
    exact (sj.znth_eq_of_mem ex).symm.trans (eq.trans (sa.znth_eq_of_mem ey))
  have r : j (range a) = range (j a) := SetTheoryMap.preservesFunction elem range.defined ![a]
  calc
    value k (range f) = value k (range a).val := congrArg (value k) (class_range_val a).symm
    _ = (j (range a)).val := (val _).symm
    _ = (range a).val := congrArg Subtype.val (r.trans (congrArg range same))
    _ = range f := class_range_val a

/-- The lock below a row is the range of its finite reserve prefix.
The prefix can be assembled within the old reserve from its members. -/
theorem freeze_stage_prefix {S D k stages n : V} (tr : IsTransitive S) (omegaS : (ω : V) ∈ S)
    (full : letI : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨ω,omegaS⟩⟩;
      (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (fn : k ∈ S ^ S) (coded : CodedElementary S k) (dS : D ∈ S)
    (seq : Seq stages) (hn : n ∈ (ω : V)) (sub : n ⊆ lh stages)
    (inside : ∀ i ∈ n, znth stages i ∈ D) (fix : ∀ i ∈ n, value k (znth stages i) = znth stages i) :
    let lock := range (stages ↾ n)
    lock ∈ S ∧ value k lock = lock ∧ lock ⊆ D ∧ ∀ i ∈ n, znth stages i ∈ lock := by
  let P (x : V) := x ∈ S
  letI : TransitiveClass P := ⟨fun ha hb => tr.transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨D,dS⟩⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  letI : IsOrdinal n := IsOrdinal.nat hn
  let f := stages ↾ n
  have ss : Seq f := seq.restrict sub
  have len : lh f = n := seq.lh_restrict sub
  have actual {x : V} (hx : x ∈ range f) : ∃ i ∈ n, x = znth stages i := by
    obtain ⟨i,entry⟩ := mem_range_iff.mp hx
    obtain ⟨orig,hi⟩ := kpair_mem_restrict_iff.mp entry
    exact ⟨i,hi,(seq.znth_eq_of_mem orig).symm⟩
  have small : range f ⊆ D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := actual hx
    exact inside i hi
  have fS : f ∈ S := tuple_in_class (⟨D,dS⟩ : Subtype P)
    ((OpenTuring.SetTheory.Coding.FormulaWords.mem_tupleUniverse _ _).mpr ⟨ss,len.symm ▸ hn,small⟩)
  let t : Subtype P := ⟨f,fS⟩
  have lockS : range f ∈ S := (class_range_val t) ▸ (range t).property
  refine ⟨lockS,factor_fixes_finite_range tr omegaS full fn coded fS ss (len.symm ▸ hn) (fun x hx => ?_),
    small,fun i hi => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := actual hx
    exact fix i hi
  · exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨seq.znth (sub _ hi),hi⟩)

/-- The reserve can request agreement on both the tuple of frozen
arguments and the next backward chart name in one finite test. -/
theorem chart_prescription {D table chart : V} (tr : IsTransitive D)
    (tableD : table ∈ D) (chartD : chart ∈ D)
    (full : letI : Nonempty (Domain (fun a b : V => a ∈ b) D) := ⟨⟨table,tableD⟩⟩;
      (Domain (fun a b : V => a ∈ b) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) :
    let tests := ((∅ : V) ⁀' table) ⁀' chart
    tests ∈ D ∧ Seq tests ∧ 0 ∈ lh tests ∧ (1 : V) ∈ lh tests ∧
      znth tests 0 = table ∧ znth tests 1 = chart := by
  let P (x : V) := x ∈ D
  letI : TransitiveClass P := ⟨fun ha hb => tr.transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨table,tableD⟩⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let a : Subtype P := ⟨table,tableD⟩
  let b : Subtype P := ⟨chart,chartD⟩
  let t := ((∅ : Subtype P) ⁀' a) ⁀' b
  have reads : t.val = (((∅ : V) ⁀' table) ⁀' chart) := by
    simp only [t,class_seqCons_val,TransitiveClass.empty_val,a,b]
  have empty : Seq (∅ : V) := by simp
  have one := empty.seqCons table
  have two := one.seqCons chart
  have len : lh (((∅ : V) ⁀' table) ⁀' chart) = SetTheory.succ (1 : V) := by rw [one.lh_seqCons,empty.lh_seqCons,lh_empty]; rfl
  have zOne : (0 : V) ∈ lh ((∅ : V) ⁀' table) := by
    rw [empty.lh_seqCons,lh_empty]
    exact mem_succ_self ∅
  have zTwo : (0 : V) ∈ lh (((∅ : V) ⁀' table) ⁀' chart) := by
    rw [one.lh_seqCons]
    exact mem_succ_iff.mpr (.inr zOne)
  have oTwo : (1 : V) ∈ lh (((∅ : V) ⁀' table) ⁀' chart) := len.symm ▸ mem_succ_self (1 : V)
  refine ⟨reads ▸ t.property,two,zTwo,oTwo,?_,?_⟩
  · apply two.znth_eq_of_mem
    apply mem_insert.mpr
    right
    apply mem_insert.mpr
    left
    rw [lh_empty,zero_def]
  · apply two.znth_eq_of_mem
    apply mem_insert.mpr
    left
    rw [empty.lh_seqCons,lh_empty]
    rfl

/-- A single equality on the requested tuple preserves every prescribed
argument, for all rows of an internally finite condition and all times. -/
theorem frozen_argument_agreement {D S g k table i m : V}
    (trD : IsTransitive D) (trS : IsTransitive S) (sub : D ⊆ S)
    (omegaD : (ω : V) ∈ D)
    (dZF : letI : Nonempty (Domain (fun a b : V => a ∈ b) D) := ⟨⟨ω,omegaD⟩⟩;
      (Domain (fun a b : V => a ∈ b) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (sZF : letI : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨ω,sub _ omegaD⟩⟩;
      (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (kf : k ∈ D ^ D) (kc : CodedElementary D k)
    (gf : g ∈ S ^ S) (gc : CodedElementary S g)
    (ts : Seq table) (inD : table ∈ D) (hi : i ∈ (ω : V)) (slot : i ∈ lh table) (hm : m ∈ (ω : V))
    (agree : value k table = value g table) :
    value k (znth (znth table i) m) = value g (znth (znth table i) m) := by
  have inner : znth table i ∈ D := (pair_components_in trD (trD.transitive table inD _ (ts.znth slot))).2
  have atI := (stage_reads_slot trD omegaD dZF kf kc inD hi).trans
    ((congrArg (fun v => znth v i) agree).trans (stage_reads_slot trS (sub _ omegaD) sZF gf gc (sub _ inD) hi).symm)
  exact (stage_reads_slot trD omegaD dZF kf kc inner hm).trans
    ((congrArg (fun v => znth v m) atI).trans (stage_reads_slot trS (sub _ omegaD) sZF gf gc (sub _ inner) hm).symm)

/-- Apply a row's agreement on its first test slot to the prescribed
argument represented in the corresponding column. -/
theorem frozen_prescription_agreement {D S W g k tests i m : V}
    (trD : IsTransitive D) (trS : IsTransitive S) (trW : IsTransitive W) (sub : D ⊆ S)
    (omegaD : (ω : V) ∈ D)
    (dZF : letI : Nonempty (Domain (fun a b : V => a ∈ b) D) := ⟨⟨ω,omegaD⟩⟩;
      (Domain (fun a b : V => a ∈ b) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (sZF : letI : Nonempty (Domain (fun a b : V => a ∈ b) S) := ⟨⟨ω,sub _ omegaD⟩⟩;
      (Domain (fun a b : V => a ∈ b) S)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (kf : k ∈ D ^ D) (kc : CodedElementary D k)
    (gf : g ∈ S ^ S) (gc : CodedElementary S g)
    (seq : Seq tests) (testD : tests ∈ D) (first : (0 : V) ∈ lh tests)
    (table : znth tests 0 ∈ OpenTuring.SetTheory.Coding.FormulaWords.tupleUniverse (℘ W))
    (slot : i ∈ lh (znth tests 0)) (hm : m ∈ (ω : V))
    (column : Seq (znth (znth tests 0) i)) (len : lh (znth (znth tests 0) i) = (ω : V))
    (agree : value k (znth tests 0) = value g (znth tests 0)) :
    let a := znth (znth (znth tests 0) i) m
    a ∈ W ∧ value k a = value g a := by
  obtain ⟨ts,time,rangeIn⟩ := (OpenTuring.SetTheory.Coding.FormulaWords.mem_tupleUniverse _ _).mp table
  have hi := (IsOrdinal.ω (V := V)).toIsTransitive.transitive _ time _ slot
  have tableD := (pair_components_in trD (trD.transitive tests testD _ (seq.znth first))).2
  have columnIn := rangeIn _ (mem_range_of_kpair_mem (ts.znth slot))
  have argument := (mem_power_iff.mp columnIn) _ (column.znth (len.symm ▸ hm))
  exact ⟨(pair_components_in trW argument).2,
    frozen_argument_agreement trD trS sub omegaD dZF sZF kf kc gf gc ts tableD hi slot hm agree⟩

set_option maxHeartbeats 1200000 in
/-- Collect the tests for all replacement rows as one internal set
sequence. The first slot freezes every old source in the condition,
and the second keeps the backward chart thread. -/
theorem tower_prescription_sequence {S W old cuts p A C names stages : V}
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (sys : CarrierSystem S old) (sub : W ⊆ S) (nat : (ω : V) ⊆ W)
    (pairs : ∀ a ∈ W, ∀ b ∈ W, (⟨a,b⟩ₖ : V) ∈ W)
    (images : ∀ t ∈ (ω : V), ∀ x ∈ W, value (znth old t) x ∈ W)
    (small : ∀ x ∈ A, ∀ t ∈ (ω : V), x ∩ znth cuts t ∈ W)
    (finite : FiniteSupport p) (entries : p ⊆ A ×ˢ C)
    (reserves : ∀ n ∈ (ω : V), let D := znth stages n
      IsTransitive D ∧ (℘ W) ∈ D ∧ znth names (SetTheory.succ n) ∈ D ∧
      ∀ live : Nonempty (Domain (fun a b : V => a ∈ b) D),
        letI := live
        (Domain (fun a b : V => a ∈ b) D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) :
    ∃ tests, ∀ n ∈ (ω : V),
      let ts := znth tests n; let table := znth ts 0
      ts ∈ znth stages n ∧ Seq ts ∧ 0 ∈ lh ts ∧ (1 : V) ∈ lh ts ∧
        znth ts 1 = znth names (SetTheory.succ n) ∧
        table ∈ OpenTuring.SetTheory.Coding.FormulaWords.tupleUniverse (℘ W) ∧
        ∀ x y, (⟨x,y⟩ₖ : V) ∈ p → ∃ i ∈ lh table, ∃ slices,
          (∀ t ∈ (ω : V), znth slices t = x ∩ znth cuts t) ∧
          Seq (znth table i) ∧ lh (znth table i) = (ω : V) ∧
          ∀ m ∈ (ω : V), znth (znth table i) m = prescribedArgument S old slices n m := by
  let sliced (x slices : V) := ∀ t ∈ (ω : V), znth slices t = x ∩ znth cuts t
  let column (n u slices : V) := Seq u ∧ lh u = (ω : V) ∧
    ∀ m ∈ (ω : V), znth u m = prescribedArgument S old slices n m
  let appears (n table x : V) := ∃ i ∈ lh table, ∃ slices, sliced x slices ∧ column n (znth table i) slices
  let law (n table : V) := ∀ x y, (⟨x,y⟩ₖ : V) ∈ p → appears n table x
  have defSliced : ℒₛₑₜ-relation[V] sliced := by unfold sliced; definability
  have argDef : ℒₛₑₜ-function₃[V] (prescribedArgument S old) := by
    have := prefix_all_definable (V := V)
    have := finiteTail_definable old
    unfold prescribedArgument
    definability
  have defColumn : ℒₛₑₜ-relation₃[V] column := by
    letI := argDef
    have ds : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => Seq (v 1)) := by definability
    have dl : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => lh (v 1) = (ω : V)) := by definability
    have dm : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ (ω : V)) := by definability
    have lhs : (ℒₛₑₜ).DefinableFunction (fun v : Fin 4 → V => znth (v 2) (v 0)) :=
      DefinableFunction₂.comp (F := znth) (DefinableFunction.projection 2) (DefinableFunction.projection 0)
    have rhs : (ℒₛₑₜ).DefinableFunction (fun v : Fin 4 → V => prescribedArgument S old (v 3) (v 1) (v 0)) :=
      DefinableFunction₃.comp (F := prescribedArgument S old) (DefinableFunction.projection 3)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have reads : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∀ m ∈ (ω : V),
        znth (v 1) m = prescribedArgument S old (v 2) (v 0) m) :=
      Definable.all (Definable.imp dm (DefinableRel.comp (P := Eq) lhs rhs))
    exact Definable.and ds (Definable.and dl reads)
  have defAppears : ℒₛₑₜ-relation₃[V] appears := by
    letI := defSliced
    letI := defColumn
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ lh (v 2)) := by definability
    have colAt : (ℒₛₑₜ).DefinableFunction (fun v : Fin 5 → V => znth (v 3) (v 1)) :=
      DefinableFunction₂.comp (F := znth) (DefinableFunction.projection 3) (DefinableFunction.projection 1)
    have existsSlice : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => ∃ s,
        sliced (v 3) s ∧ column (v 1) (znth (v 2) (v 0)) s) :=
      Definable.exs (Definable.and
        (DefinableRel.comp (P := sliced) (DefinableFunction.projection 4) (DefinableFunction.projection 0))
        (DefinableRel₃.comp (P := column) (DefinableFunction.projection 2) colAt (DefinableFunction.projection 0)))
    exact Definable.exs (Definable.and inside existsSlice)
  have defLaw : ℒₛₑₜ-relation[V] law := by
    letI := defAppears
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => (⟨v 1,v 0⟩ₖ : V) ∈ p) := by definability
    have valid : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => appears (v 2) (v 3) (v 1)) :=
      DefinableRel₃.comp (P := appears) (DefinableFunction.projection 2)
        (DefinableFunction.projection 3) (DefinableFunction.projection 1)
    have one : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => ∀ y, (⟨v 0,y⟩ₖ : V) ∈ p → appears (v 1) (v 2) (v 0)) :=
      Definable.all (Definable.imp inside valid)
    exact Definable.all one
  obtain ⟨tables,read⟩ := choose_natural_family law defLaw dc fun n hn =>
    finite_prescriptions n hn sys sub nat pairs images small finite entries
  let ts (n : V) := ((∅ : V) ⁀' znth tables n) ⁀' znth names (SetTheory.succ n)
  have td : ℒₛₑₜ-function₁[V] ts := by unfold ts seqCons; definability
  obtain ⟨tests,_,_,atTest⟩ := sequence_of_natural_function ts td
  refine ⟨tests,fun n hn => ?_⟩
  dsimp only
  rw [atTest n hn]
  let D := znth stages n
  obtain ⟨tr,wD,nameD,full⟩ := reserves n hn
  let P (x : V) := x ∈ D
  letI : TransitiveClass P := ⟨fun ha hb => tr.transitive _ ha _ hb,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨⟨℘ W,wD⟩⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full inferInstance
  have tableD : znth tables n ∈ D :=
    tuple_in_class (⟨℘ W,wD⟩ : Subtype P) (read n hn).1
  obtain ⟨inD,seq,first,second,freeze,name⟩ := chart_prescription tr tableD nameD (full ⟨⟨℘ W,wD⟩⟩)
  refine ⟨inD,seq,first,second,name,?_⟩
  rw [show znth (ts n) 0 = znth tables n from freeze]
  exact read n hn

end OpenTuring.Theory.I0.Iteration.InverseReflection
