module
public import OpenTuring.Theory.I0.Iteration.Limit.StageMaps
public import OpenTuring.Theory.I0.Iteration.Limit.TailCollapseRank

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary at_iff_mem_kpair ReadsTuple mem_universe)
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Y : V}
variable [(ConstructiblePoint Y)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {j : (ConstructiblePoint Y) → (ConstructiblePoint Y)} (elementary : Elementary (· ∈ ·) j)
include elementary

private theorem fixed_natural_of_graph {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (graph : ∀ x : (ConstructiblePoint Y), ∀ y, R x.val y ↔ y = (j x).val) : ∀ i ∈ (ω : (ConstructiblePoint Y)), j i = i := by
  let nat (i : V) (hi : i ∈ (ω : V)) : (ConstructiblePoint Y) := ⟨i,class_mem (OpenTuring.SetTheory.Classes.ordinal_in_class Y (Ordinal.ω (V := V))) hi⟩
  have diagonal : ∀ i ∈ (ω : V), R i i := by
    apply naturalNumber_induction (fun i => R i i) (by definability)
    · have empty : SetTheory.IsEmpty (j (∅ : (ConstructiblePoint Y))) := (SetTheoryMap.relation elementary SetTheory.IsEmpty.defined ![(∅ : (ConstructiblePoint Y))]).mp (by simp)
      have eq := congrArg Subtype.val (isEmpty_iff_eq_empty.mp empty)
      have edge := (graph (∅ : (ConstructiblePoint Y)) _).mpr eq.symm
      simpa only [TransitiveClass.empty_val,zero_def] using edge
    · intro i hi prev
      let a := nat i hi
      have fixed : j a = a := Subtype.ext ((graph a i).mp prev).symm
      have mapped : j (SetTheory.succ a) = SetTheory.succ (j a) := SetTheoryMap.preservesFunction elementary succ.defined ![a]
      rw [fixed] at mapped
      have edge := (graph (SetTheory.succ a) _).mpr (congrArg Subtype.val mapped.symm)
      simpa only [TransitiveClass.succ_val] using edge
  intro i hi
  exact Subtype.ext ((graph i _).mp (diagonal i.val ((TransitiveClass.omega_val (P := RelativeConstructible Y) TransitiveClass.ContainsOmega.omega_mem) ▸ (show i.val ∈ (ω : (ConstructiblePoint Y)).val from hi)))).symm

/-- An actual set restriction of an elementary class map preserves all
internally coded formulas, including words of nonstandard length. -/
theorem coded_elementary_of_class_restriction {D : (ConstructiblePoint Y)} {g : V}
    (fixed : ∀ i ∈ (ω : (ConstructiblePoint Y)), j i = i) (atD : j D = D) (fn : g ∈ D.val ^ D.val)
    (graph : ∀ x : (ConstructiblePoint Y), x ∈ D → ∀ y, At (fun a b : V => a ∈ b) g x.val y ↔ y = (j x).val) :
    CodedElementary D.val g := by
  have valid : g ∈ OpenTuring.SetTheory.Coding.SetAssignments.assignments D.val := by
    apply (mem_universe _ _).mpr
    constructor
    · intro p hp s hs x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
      exact ((((OpenTuring.SetTheory.Coding.SetAssignments.kpair_is_pair u v) s).mp hs).2 x hx).elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
    · intro x
      let a : (ConstructiblePoint Y) := ⟨x.val,class_mem D.property x.property⟩
      exact ⟨_,(graph a x.property _).mpr rfl,fun _ h => (graph a x.property _).mp h⟩
  refine ⟨valid,?_⟩
  intro word wf i hi args tuple images reads
  let ωrank := Ordinal.ω (V := V)
  obtain ⟨u,_,formed,len,_,numeric,truth⟩ := formula_word_in_carrier ωrank
    (fun _ smaller => ω_succ_closed smaller) (OpenTuring.SetTheory.Rank.ordinal_subset_level ωrank) wf
  let code : (ConstructiblePoint Y) := ⟨u,numeric_word_in_class formed numeric⟩
  have codeFixed := OpenTuring.Theory.I0.Iteration.fixes_numeric_word elementary fixed code formed numeric
  have nat : i ∈ (ω : V) := (show IsTransitive (ω : V) from inferInstance).transitive _ wf.2.1 _ hi
  let t : (ConstructiblePoint Y) := ⟨i,class_mem (OpenTuring.SetTheory.Classes.ordinal_in_class Y (Ordinal.ω (V := V))) nat⟩
  have tFixed := fixed t (show i ∈ (ω : (ConstructiblePoint Y)).val by rwa [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)])
  have finite : lh args ∈ (ω : V) := tuple.2.1.symm ▸ (wf.2.2 i hi).1
  have argsIn := (mem_tupleUniverse D.val args).mpr ⟨tuple.1,finite,tuple.2.2⟩
  let a : (ConstructiblePoint Y) := ⟨args,tuple_in_class D argsIn⟩
  obtain ⟨seq,finiteA,_⟩ := (mem_tupleUniverse D a).mp ((class_tuple_iff D a).mpr argsIn)
  obtain ⟨seqJ,lenJ,nthJ⟩ := SetTheoryMap.sequence elementary seq (fixed _ finiteA)
    (fun q hq => fixed q ((show IsTransitive (ω : (ConstructiblePoint Y)) from inferInstance).transitive _ finiteA _ hq))
  have actual : ReadsTuple g args (j a).val := by
    refine ⟨(class_seq_iff _).mp seqJ, (class_lh_val _).symm.trans ((congrArg Subtype.val lenJ).trans (class_lh_val a)),?_⟩
    intro k hk
    have hk' : k ∈ (lh a).val := (class_lh_val a).symm ▸ hk
    let q : (ConstructiblePoint Y) := ⟨k,class_mem (lh a).property hk'⟩
    have hq : q ∈ lh a := hk'
    have inside : znth a q ∈ D := by
      change (znth a q).val ∈ D.val
      rw [class_znth_val]
      exact tuple.2.2 _ (mem_range_of_kpair_mem (tuple.1.znth hk))
    have edge := (graph (znth a q) inside _).mpr (congrArg Subtype.val (nthJ q hq))
    simpa only [class_znth_val] using edge
  have eq := reads.unique valid tuple.1 tuple.2.2 actual
  have inner := (class_formula_word_iff code).mpr formed
  have transfer := SetTheoryMap.relation elementary (satisfies_defines (V := (ConstructiblePoint Y))) ![D,code,t,a]
  change Satisfies D code t a ↔ Satisfies (j D) (j code) (j t) (j a) at transfer
  rw [atD,codeFixed,tFixed] at transfer
  rw [eq]
  exact (truth _ i args).symm.trans ((class_satisfies_iff inner).symm.trans
    (transfer.trans ((class_satisfies_iff inner).trans (truth _ i _))))

/-- A definable elementary self-embedding of the first-limit model L(Y)
that fixes Y and moves an element of Y yields the rank witness in L(Y,k)
once adjoining its actual power-set restriction k adds no subsets of Y. -/
theorem rank_extension_of_class_map (γ : Ordinal V)
    (rank : (cumulativeLevel (⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y γ.succ⟩ : (ConstructiblePoint Y))).val = Y)
    {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (graph : ∀ x : (ConstructiblePoint Y), ∀ y, R x.val y ↔ y = (j x).val)
    (atY : j (basePoint Y) = basePoint Y) (moves : ∃ x : (ConstructiblePoint Y), x ∈ basePoint Y ∧ j x ≠ x) :
    ∃ k ∈ (℘ (basePoint Y)).val ^ (℘ (basePoint Y)).val,
      (∀ x ∈ (℘ (basePoint Y)).val, ∀ y, At (fun a b : V => a ∈ b) k x y ↔ R x y) ∧
      ((∀ a ⊆ Y, RelativeConstructible (extensionBase Y k) a → RelativeConstructible Y a) →
        letI := class_zf (extensionBase Y k)
        (ExtendedPoint Y k)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) := by
  let C := basePoint Y
  let D := ℘ C
  have fixed : j D = D := by
    have h : j D = ℘ (j C) := SetTheoryMap.preservesFunction elementary power.defined ![C]
    rwa [atY] at h
  have total (x : V) (hx : x ∈ D.val) : ∃! y, R x y := by
    let a : (ConstructiblePoint Y) := ⟨x,class_mem D.property hx⟩
    exact ⟨_,(graph a _).mpr rfl,fun _ h => (graph a _).mp h⟩
  have bounded (x : V) (hx : x ∈ D.val) (y : V) (hit : R x y) : y ∈ D.val := by
    let a : (ConstructiblePoint Y) := ⟨x,class_mem D.property hx⟩
    exact ((graph a y).mp hit).symm ▸ (fixed ▸ (elementary.mem_iff a D).mp hx : j a ∈ D)
  obtain ⟨k,fn,raw⟩ := relation_graph_exists D.val D.val R defined total bounded
  have edge (x : V) (hx : x ∈ D.val) (y : V) := (at_iff_mem_kpair k x y).trans (raw x hx y)
  have coded := coded_elementary_of_class_restriction elementary (fixed_natural_of_graph elementary defined graph)
    fixed fn (fun a ha y => (edge a.val ha y).trans (graph a y))
  refine ⟨k,fn,edge,fun noNew => extension_models_relative_rank γ rank noNew coded ?_⟩
  obtain ⟨x,hx,moved⟩ := moves
  let idx : ConstructiblePoint Y := ⟨γ.succ,OpenTuring.SetTheory.Classes.ordinal_in_class Y γ.succ⟩
  have trans : IsTransitive Y := rank ▸ (TransitiveClass.transitive_iff (cumulativeLevel idx)).mp
    (OpenTuring.SetTheory.Rank.level_transitive ((TransitiveClass.ordinal_iff idx).mpr γ.succ.ordinal).toOrdinal)
  have inD : x.val ∈ D.val := (TransitiveClass.power_mem_iff C x.val).mpr ⟨trans.transitive _ hx,x.property⟩
  exact ⟨x.val,hx,fun h => moved (Subtype.ext ((graph x _).mp ((edge x.val inD _).mp h)).symm)⟩

end OpenTuring.SetTheory.RelativeHierarchy
