module
public import OpenTuring.SetTheory.Classes.Coded.HullMaps
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Lift
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Roots

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair CodedElementary ReadsTuple mem_universe)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A lower graph computes the whole carrier map whenever images of
lower-rank sets cover the lower rank. This applies inside a transitive
reserve stage even when its elementary map is external to that stage. -/
theorem lift_of_elementary_lower {j : V → V} (elem : Elementary (· ∈ ·) j) {W g : V}
    (fixW : j W = W) (gfn : g ∈ W ^ W) (lower : ∀ x ∈ W, value g x = j x)
    (subsets : ∀ d ∈ W, ∀ a ⊆ d, a ∈ W) (cofinal : ∀ b ∈ W, ∃ d ∈ W, b ∈ j d)
    {A : V} (inC : A ∈ ℘ W) : carrierLift W g A = j A := by
  letI := IsFunction.of_mem gfn
  have jSub : j A ⊆ W := by
    have h := (SetTheoryMap.relation elem Subset.defined_isSubsetOf ![A,W]).mp (mem_power_iff.mp inC)
    change j A ⊆ j W at h
    rwa [fixW] at h
  have cut (d : V) : j (A ∩ d) = j A ∩ j d := SetTheoryMap.preservesFunction elem inter.defined ![A,d]
  apply mem_ext_iff.mpr
  intro b
  rw [lift_reads]
  constructor
  · rintro ⟨_,d,_,z,entry,bz⟩
    have hit := (value_of_entry entry).symm.trans (lower _ (mem_of_mem_functions gfn entry).1)
    exact (mem_inter_iff.mp ((hit.trans (cut d)) ▸ bz)).1
  · intro bA
    obtain ⟨d,hd,bd⟩ := cofinal b (jSub b bA)
    have small := subsets d hd (A ∩ d) (fun x hx => (mem_inter_iff.mp hx).2)
    exact ⟨jSub b bA,d,hd,j (A ∩ d),lower _ small ▸ function_value_entry gfn small,
      (cut d).symm ▸ mem_inter_iff.mpr ⟨bA,bd⟩⟩

/-- A carrier chart need not itself be fixed. Its image and the lower
graph determine the action on the entire stage. -/
theorem restrict_using_chart {j : V → V} (elem : Elementary (· ∈ ·) j) {D W g q : V}
    (fixD : j D = D) (fixW : j W = W) (gfn : g ∈ W ^ W) (lower : ∀ x ∈ W, value g x = j x)
    (subsets : ∀ d ∈ W, ∀ a ⊆ d, a ∈ W) (cofinal : ∀ b ∈ W, ∃ d ∈ W, b ∈ j d)
    (chart : q ∈ D ^ (℘ W)) (onto : range q = D) :
    ∃ h ∈ D ^ D, ∀ x ∈ D, value h x = j x := by
  let R (x y : V) := ∃ a ∈ ℘ W, value q a = x ∧ value (j q) (carrierLift W g a) = y
  have defR : ℒₛₑₜ-relation[V] R := by
    let _ := carrierLift_definable W
    unfold R
    definability
  have read {x : V} (hx : x ∈ D) (y : V) : R x y ↔ y = j x := by
    letI := IsFunction.of_mem chart
    have calcMap (a : V) (ha : a ∈ ℘ W) : value (j q) (carrierLift W g a) = j (value q a) := by
      rw [lift_of_elementary_lower elem fixW gfn lower subsets cofinal ha]
      exact (SetTheoryMap.preservesFunction elem value.defined ![q,a]).symm
    constructor
    · rintro ⟨a,ha,rfl,eq⟩
      exact eq.symm.trans (calcMap a ha)
    · rintro rfl
      obtain ⟨a,entry⟩ := mem_range_iff.mp (onto.symm ▸ hx)
      have ha := (mem_of_mem_functions chart entry).1
      exact ⟨a,ha,value_of_entry entry,(calcMap a ha).trans (congrArg j (value_of_entry entry))⟩
  have live (x : V) (hx : x ∈ D) : ∃! y, R x y := ⟨_,(read hx _).mpr rfl,fun y hy => (read hx y).mp hy⟩
  obtain ⟨h,fn,rows⟩ := relation_graph_exists D D R defR live
    (fun x hx y hy => ((read hx y).mp hy).symm ▸ (fixD ▸ (elem.mem_iff x D).mp hx : j x ∈ D))
  exact ⟨h,fn,fun x hx => (read hx _).mp ((rows x hx _).mp (function_value_entry fn hx))⟩

/-- A set restriction of a self-map of this model preserves its internally
coded satisfaction relation. The model need not be a constructible class. -/
theorem coded_of_internal_restriction {j : V → V} (elem : Elementary (· ∈ ·) j) {D h : V}
    (fixed : j D = D) (nat : ∀ i ∈ (ω : V), j i = i) (fn : h ∈ D ^ D) (rows : ∀ x ∈ D, value h x = j x) :
    CodedElementary D h := by
  letI := IsFunction.of_mem fn
  have valid : h ∈ OpenTuring.SetTheory.Coding.SetAssignments.assignments D := by
    apply (mem_universe _ _).mpr
    constructor
    · intro p hp s hs x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn _ hp)
      exact ((((OpenTuring.SetTheory.Coding.SetAssignments.kpair_is_pair a b) s).mp hs).2 x hx).elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb)
    · intro x
      obtain ⟨y,entry,unique⟩ := exists_unique_of_mem_function fn x.val x.property
      exact ⟨y,(at_iff_mem_kpair _ _ _).mpr entry,fun z hz => unique z ((at_iff_mem_kpair _ _ _).mp hz)⟩
  refine ⟨valid,?_⟩
  intro word wf i hi args tuple images reads
  let ωrank := Ordinal.ω (V := V)
  obtain ⟨u,_,formed,len,_,numeric,truth⟩ := formula_word_in_carrier ωrank
    (fun _ b => ω_succ_closed b) (OpenTuring.SetTheory.Rank.ordinal_subset_level ωrank) wf
  have wu := map_numeric_word elem nat formed numeric
  have index := nat i ((show IsTransitive (ω : V) from inferInstance).transitive _ wf.2.1 _ hi)
  have length : lh args ∈ (ω : V) := tuple.2.1.symm ▸ (wf.2.2 i hi).1
  obtain ⟨sq,same,slots⟩ := map_finite_tuple elem nat tuple.1 length
  have jReads : ReadsTuple h args (j args) := by
    refine ⟨sq,same,fun k hk => ?_⟩
    have inside := tuple.2.2 _ (mem_range_of_kpair_mem (tuple.1.znth hk))
    rw [slots k hk,← rows _ inside]
    exact (at_iff_mem_kpair _ _ _).mpr (function_value_entry fn inside)
  have image := reads.unique valid tuple.1 tuple.2.2 jReads
  have e := SetTheoryMap.relation elem satisfies_defines ![D,u,i,args]
  change Satisfies D u i args ↔ Satisfies (j D) (j u) (j i) (j args) at e
  rw [fixed,wu,index] at e
  rw [image]
  exact (truth D i args).symm.trans (e.trans (truth D i _))

/-- The Martin root argument applies to charted domains inside a reserve
model from the lower graph alone. -/
theorem enriched_root_from_chart {j : V → V} (elem : Elementary (· ∈ ·) j) {D W g q κ β A B : V}
    (fixD : j D = D) (fixW : j W = W) (gfn : g ∈ W ^ W) (lower : ∀ x ∈ W, value g x = j x)
    (subsets : ∀ d ∈ W, ∀ a ⊆ d, a ∈ W) (cofinal : ∀ b ∈ W, ∃ d ∈ W, b ∈ j d)
    (chart : q ∈ D ^ (℘ W)) (onto : range q = D) (WD : W ⊆ D) (gD : g ∈ D)
    (nat : ∀ i ∈ (ω : V), j i = i) (ord : IsOrdinal κ) (rankIn : OpenTuring.SetTheory.Rank.cumulativeLevel κ ⊆ D)
    (critIn : κ ∈ D) (moves : κ ∈ j κ) (fixed : ∀ u ∈ κ, u ∈ D ∧ j u = u)
    (below : β ∈ κ) (aIn : A ∈ D) (bIn : B ∈ D)
    (extra : SetTheorySemisentence 3) (par : V)
    (available : ∀ h ∈ D ^ D, (∀ x ∈ D, value h x = j x) → extra.Evalb ![h,κ,j par]) :
    ∃ k c, RootWitness D W κ β A (j A) B g k c ∧ extra.Evalb ![k,c,par] := by
  obtain ⟨h,fn,reads⟩ := restrict_using_chart elem fixD fixW gfn lower subsets cofinal chart onto
  have restricts : (h ↾ W) = g := by
    apply mem_ext_iff.mpr
    intro p
    letI := IsFunction.of_mem fn
    letI := IsFunction.of_mem gfn
    constructor
    · intro hit
      obtain ⟨edge,x,hx,y,rfl⟩ := mem_restrict_iff.mp hit
      have eq := (lower x hx).trans ((reads x (WD x hx)).symm.trans (value_of_entry edge))
      exact eq ▸ function_value_entry gfn hx
    · intro edge
      obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function gfn _ edge)
      have eq := (reads x (WD x hx)).trans ((lower x hx).symm.trans (value_of_entry edge))
      exact kpair_mem_restrict_iff.mpr ⟨eq ▸ function_value_entry fn (WD x hx),hx⟩
  obtain ⟨k,c,ok,law⟩ := enriched_square_root elem fixD fixW fn (coded_of_internal_restriction elem fixD nat fn reads)
    reads (restricts.symm ▸ gD) rankIn ord critIn moves (fun u hu => ⟨(reads u (fixed u hu).1).trans (fixed u hu).2,(fixed u hu).2⟩)
    below aIn bIn extra par (available h fn reads)
  exact ⟨k,c,(congrArg (fun low => RootWitness D W κ β A (j A) B low k c) restricts).mp ok,law⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
