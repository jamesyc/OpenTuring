module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterLift

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Language
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary ReadsTuple at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem fixed_record_word {j : V → V} (elem : Elementary (· ∈ ·) j)
    (fixed : ∀ i ∈ (ω : V), j i = i) {w : V} (inRecords : w ∈ formulaRecordTuples V) : j w = w := by
  obtain ⟨sw,finite,records⟩ := (mem_tupleUniverse _ _).mp inRecords
  have natBelow := (show IsTransitive (ω : V) from inferInstance).transitive _ finite
  obtain ⟨sj,len,values⟩ := SetTheoryMap.sequence elem sw (fixed _ finite) (fun i hi => fixed i (natBelow i hi))
  have pair (x y : V) : j (⟨x,y⟩ₖ : V) = (⟨j x,j y⟩ₖ : V) :=
    SetTheoryMap.preservesFunction elem kpair.defined ![x,y]
  apply sj.lh_ext sw len
  intro i x y hx hy
  have hi := sw.lt_lh_of_mem hy
  have record := records _ (mem_range_of_kpair_mem (sw.znth hi))
  obtain ⟨a,ha,p,hp,eq⟩ := mem_prod_iff.mp record
  obtain ⟨tag,htag,q,hq,e₂⟩ := mem_prod_iff.mp hp
  obtain ⟨b,hb,c,hc,e₃⟩ := mem_prod_iff.mp hq
  have fixedAt : j (znth w i) = znth w i := by
    rw [eq,e₂,e₃,pair,pair,pair,fixed _ ha,fixed _ htag,fixed _ hb,fixed _ hc]
  rw [← sj.znth_eq_of_mem hx,← sw.znth_eq_of_mem hy,values i hi,fixedAt]

/-- The set of edges may live in the larger model. All internal finite
words and tuples still have source representatives by normalization
and preservation of the tuple universe under the end embedding. -/
theorem coded_elementary_across_endEmbedding (e : MembershipEndEmbedding V W) {j : V → V}
    (elem : Elementary (· ∈ ·) j) (fixedNat : ∀ i ∈ (ω : V), j i = i)
    {D : V} (fixD : j D = D) {g : W} (fn : g ∈ e.toEmbedding D ^ e.toEmbedding D)
    (graph : ∀ a ∈ D, value g (e.toEmbedding a) = e.toEmbedding (j a)) :
    CodedElementary (e.toEmbedding D) g := by
  let f := e.toEmbedding
  have assigns := function_mem_assignments fn
  letI := IsFunction.of_mem fn
  refine ⟨assigns,?_⟩
  intro word wf i hi args tuple images reads
  let om := Ordinal.ω (V := W)
  obtain ⟨u,_,formed,len,_,numeric,truth⟩ := formula_word_in_carrier om
    (fun _ h => ω_succ_closed h) (OpenTuring.SetTheory.Rank.ordinal_subset_level om) wf
  have inRecord : u ∈ formulaRecordTuples W := by
    apply (mem_tupleUniverse _ _).mpr
    refine ⟨formed.1,formed.2.1,fun z hz => ?_⟩
    obtain ⟨n,entry⟩ := mem_range_iff.mp hz
    obtain ⟨a,ha,t,ht,b,hb,c,hc,shape⟩ := numeric n (formed.1.lt_lh_of_mem entry)
    rw [← formed.1.znth_eq_of_mem entry,shape,nodeRecord]
    exact kpair_mem_iff.mpr ⟨ha,kpair_mem_iff.mpr ⟨ht,kpair_mem_iff.mpr ⟨hb,hc⟩⟩⟩
  have oldRecord : u ∈ f (formulaRecordTuples V) := by
    change u ∈ f (OpenTuring.SetTheory.Classes.formulaRecordTuples V)
    rw [e.map_record_tuples]
    exact inRecord
  obtain ⟨w₀,hw₀,rfl⟩ := (e.mem_image_iff _ _).mp oldRecord
  have sw₀ := ((mem_tupleUniverse _ _).mp hw₀).1
  have sourceWord := (e.map_word_iff sw₀).mp formed
  have inside : i ∈ f (lh w₀) := by
    rw [e.map_length _ sw₀,len]
    exact hi
  obtain ⟨n,hn,rfl⟩ := (e.mem_image_iff _ _).mp inside
  have arity : lh args ∈ (ω : W) := tuple.2.1.symm ▸ (wf.2.2 _ hi).1
  have checkedTuple : args ∈ f (tupleUniverse D) := by
    rw [e.map_tuple_universe]
    exact (mem_tupleUniverse _ _).mpr ⟨tuple.1,arity,tuple.2.2⟩
  obtain ⟨a,ha,rfl⟩ := (e.mem_image_iff _ _).mp checkedTuple
  obtain ⟨aseq,alen,arange⟩ := (mem_tupleUniverse _ _).mp ha
  obtain ⟨jseq,jlen,jval⟩ := SetTheoryMap.sequence elem aseq (fixedNat _ alen)
    (fun v hv => fixedNat _ ((show IsTransitive (ω : V) from inferInstance).transitive _ alen _ hv))
  have actual : ReadsTuple g (f a) (f (j a)) := by
    refine ⟨e.map_seq _ jseq,(e.map_length _ jseq).symm.trans
      ((congrArg f jlen).trans (e.map_length _ aseq)),fun k hk => ?_⟩
    have kIn : k ∈ f (lh a) := (e.map_length _ aseq).symm ▸ hk
    obtain ⟨v,hv,rfl⟩ := (e.mem_image_iff _ _).mp kIn
    rw [← e.map_znth aseq,← e.map_znth jseq,jval v hv]
    have zIn := arange _ (mem_range_of_kpair_mem (aseq.znth hv))
    have edge := function_value_entry fn ((e.mem_iff _ _).mpr zIn)
    rw [graph _ zIn] at edge
    exact (at_iff_mem_kpair _ _ _).mpr edge
  have same := ReadsTuple.unique assigns tuple.1 tuple.2.2 reads actual
  have nat : n ∈ (ω : V) := (show IsTransitive (ω : V) from inferInstance).transitive _ sourceWord.2.1 _ hn
  have transfer := SetTheoryMap.relation elem (satisfies_defines (V := V)) ![D,w₀,n,a]
  change Satisfies D w₀ n a ↔ Satisfies (j D) (j w₀) (j n) (j a) at transfer
  rw [fixD,fixed_record_word elem fixedNat hw₀,fixedNat n nat] at transfer
  rw [same]
  have left := e.map_satisfies (d := D) (i := n) (args := a) sourceWord
  have right := e.map_satisfies (d := D) (i := n) (args := j a) sourceWord
  exact (truth (f D) (f n) (f a)).symm.trans
    (left.trans (transfer.trans (right.symm.trans (truth (f D) (f n) (f (j a))))))

/-- The exact strengthened-rank sentence is verified in the larger
extension, without requiring the rank graph to be a set in the
smaller generic model. -/
theorem strengthened_across_endEmbedding (e : MembershipEndEmbedding V W) {j : V → V}
    (elem : Elementary (· ∈ ·) j) (fixedNat : ∀ i ∈ (ω : V), j i = i)
    (height : Ordinal W) {D : V} (rank : e.toEmbedding D = cumulativeLevel height.succ.succ.val)
    (fixD : j D = D) (choice : OrdinalChoice.HistoryChoice height.val)
    {g : W} (fn : g ∈ e.toEmbedding D ^ e.toEmbedding D)
    (graph : ∀ a ∈ D, value g (e.toEmbedding a) = e.toEmbedding (j a))
    (moved : ∃ a ∈ D, j a ≠ a) : W↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  have coded := coded_elementary_across_endEmbedding e elem fixedNat fixD fn graph
  obtain ⟨a,ha,different⟩ := moved
  have mem : e.toEmbedding a ∈ e.toEmbedding D := (e.mem_iff _ _).mpr ha
  refine OrdinalChoice.models_strengthened.mpr ⟨height,g,choice,rank ▸ coded,e.toEmbedding a,rank ▸ mem,fun h => ?_⟩
  letI := IsFunction.of_mem fn
  exact different (e.toEmbedding.injective ((graph a ha).symm.trans
    (value_of_entry ((at_iff_mem_kpair _ _ _).mp h))))

/-- A presentation by codes in the larger extension supplies an
internal graph of the transported rank map. The elementary map
itself only acts on the smaller extension. -/
theorem strengthened_across_endEmbedding_codes (e : MembershipEndEmbedding V W) {j : V → V}
    (elem : Elementary (· ∈ ·) j) (fixNat : ∀ i ∈ (ω : V), j i = i)
    (height : Ordinal W) {D : V} (rank : e.toEmbedding D = cumulativeLevel height.succ.succ.val)
    (fixD : j D = D) (choice : OrdinalChoice.HistoryChoice height.val) (moved : ∃ a ∈ D, j a ≠ a)
    {C : W} (eval image : W → W) (deval : ℒₛₑₜ-function₁[W] eval) (dimage : ℒₛₑₜ-function₁[W] image)
    (cover : ∀ x ∈ e.toEmbedding D, ∃ a ∈ C, eval a = x)
    (agrees : ∀ a ∈ C, ∀ x ∈ D, eval a = e.toEmbedding x → image a = e.toEmbedding (j x)) :
    W↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  let A := e.toEmbedding D
  let rel (x y : W) := ∃ a ∈ C, eval a = x ∧ image a = y
  have defined : ℒₛₑₜ-relation[W] rel := by unfold rel; definability
  let g := boundedRelationGraph A A rel defined
  have edge (x y : W) : (⟨x,y⟩ₖ : W) ∈ g ↔ x ∈ A ∧ y ∈ A ∧ rel x y := boundedRelationGraph_reads
  have legal (x : V) (hx : x ∈ D) : (⟨e.toEmbedding x,e.toEmbedding (j x)⟩ₖ : W) ∈ g := by
    have inside := (e.mem_iff _ _).mpr hx
    obtain ⟨a,ha,out⟩ := cover _ inside
    have inD : j x ∈ D := fixD ▸ (elem.mem_iff _ _).mp hx
    exact (edge _ _).mpr ⟨inside,(e.mem_iff _ _).mpr inD,a,ha,out,agrees a ha x hx out⟩
  have gf : g ∈ A ^ A := mem_function.intro (fun _ h => (mem_boundedRelationGraph.mp h).1) fun x hx => by
    obtain ⟨z,hz,rfl⟩ := (e.mem_image _ _).mp hx
    refine ⟨_,legal z hz,fun y hy => ?_⟩
    obtain ⟨a,ha,evalA,imageA⟩ := ((edge _ _).mp hy).2.2
    exact imageA.symm.trans (agrees a ha z hz evalA)
  letI := IsFunction.of_mem gf
  exact strengthened_across_endEmbedding e elem fixNat height rank fixD choice gf
    (fun x hx => value_of_entry (legal x hx)) moved

end OpenTuring.SetTheory.Forcing
