module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
public import OpenTuring.SetTheory.Classes.Coded.Extension
public import OpenTuring.SetTheory.Classes.Coded.SmallStageCovers

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem definableSubsets mem_definableSubsets relativeConstructibleStage stage_in_class stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (OrdinalCover)


open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverseDef)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Finite sequences of four natural-number fields suffice for formula
descriptors of arbitrary definable subsets. -/
@[expose] noncomputable def formulaRecordTuples (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : V :=
  tupleUniverse ((ω : V) ×ˢ ((ω : V) ×ˢ ((ω : V) ×ˢ (ω : V))))

theorem rank_contains_formula_record_tuples (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) :
    formulaRecordTuples V ⊆ cumulativeLevel (γ.succ : V) := by
  intro t ht
  obtain ⟨seq,finite,rangeIn⟩ := (mem_tupleUniverse _ _).mp ht
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro p hp
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function seq.IsFunction.mem_function p hp)
  obtain ⟨a,ha,q,hq,rfl⟩ := mem_prod_iff.mp (rangeIn z hz)
  obtain ⟨b,hb,s,hs,rfl⟩ := mem_prod_iff.mp hq
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_prod_iff.mp hs
  have index := IsTransitive.ω.transitive _ finite i (seq.lt_lh_iff.mpr hi)
  exact pair_at_limit γ closed (naturals i index) (pair_at_limit γ closed (naturals a ha)
    (pair_at_limit γ closed (naturals b hb) (pair_at_limit γ closed (naturals c hc) (naturals d hd))))

theorem descriptors_of_record_tuples {C S y : V} (contains : formulaRecordTuples V ⊆ C)
    (hy : y ∈ definableSubsets S) :
    ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a) := by
  obtain ⟨w,wf,i,hi,args,tuple,arity,truth⟩ := ((mem_definableSubsets _ _).mp hy).2
  let δ := Ordinal.ω (V := V)
  obtain ⟨u,_,uf,len,arities,numeric,agree⟩ :=
    formula_word_in_carrier δ (fun _ h => ω_succ_closed h) (OpenTuring.SetTheory.Rank.ordinal_subset_level δ) wf
  have inside : u ∈ formulaRecordTuples V := by
    apply (mem_tupleUniverse _ _).mpr
    refine ⟨uf.1,uf.2.1,fun z hz => ?_⟩
    obtain ⟨j,entry⟩ := mem_range_iff.mp hz
    obtain ⟨a,ha,b,hb,c,hc,d,hd,shape⟩ := numeric j (uf.1.lt_lh_of_mem entry)
    rw [← uf.1.znth_eq_of_mem entry,shape,nodeRecord]
    exact mem_prod_iff.mpr ⟨a,ha,_,mem_prod_iff.mpr ⟨b,hb,_,mem_prod_iff.mpr ⟨c,hc,d,hd,rfl⟩,rfl⟩,rfl⟩
  exact ⟨u,contains u inside,uf,i,len.symm ▸ hi,args,tuple,(arities i hi).trans arity,
    fun a ha => (truth a ha).trans (agree S i (args ⁀' a)).symm⟩

/-- An inhabited carrier covering each pair and finite word generates
covers at every stage above a covered initial stage. The carrier needs
only contain numeric formula descriptors in this same model. -/
theorem sets_covered_from_charts {base : V} [(ConstructiblePoint base)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (C : ConstructiblePoint base) (populated : IsNonempty C)
    (contains : formulaRecordTuples (ConstructiblePoint base) ⊆ C)
    {square : ConstructiblePoint base} (pairFn : square ∈ (C ×ˢ C) ^ C) (pairOnto : range square = C ×ˢ C)
    (tuples : OrdinalCover C (tupleUniverse C))
    (initial : OrdinalCover C (⟨relativeConstructibleStage base ((⊥ : Ordinal V) : V),stage_in_class base ⊥⟩ : ConstructiblePoint base))
    (Y : ConstructiblePoint base) (inhabited : IsNonempty Y) : OrdinalCover C Y := by
  obtain ⟨ct,cTuples⟩ := tuples.exists_code
  obtain ⟨cc,cSelf⟩ := (OrdinalCover.carrier C).exists_code
  obtain ⟨cw,cOmega⟩ := (OrdinalCover.ordinal C populated (Ordinal.ω (V := ConstructiblePoint base))).exists_code
  obtain ⟨ci,cInitial⟩ := initial.exists_code
  obtain ⟨h,ord,member⟩ := Y.property
  let β := ord.toOrdinal
  have covered := (stage_cover_from_charts C (fun hy => descriptors_of_record_tuples contains hy) populated pairFn pairOnto
    cTuples cSelf cOmega cInitial β).2.cover
  exact covered.subset (fun y hy => (stages_transitive base β).transitive Y.val member y.val hy) inhabited

/-- The carrier data needed when adjoining a predicate are internal
first-order properties and can be transported along an elementary map. -/
structure CarrierPresentation (C : V) : Prop where
  populated : IsNonempty C
  records : formulaRecordTuples V ⊆ C
  square : ∃ q ∈ (C ×ˢ C) ^ C, range q = C ×ˢ C
  words : ∃ q ∈ tupleUniverse C ^ C, range q = tupleUniverse C
  covers : ∀ S : V, IsNonempty S → OrdinalCover C S

private def tupleSetDef : SetTheorySemisentence 2 := “out C. ∀ t, t ∈ out ↔ !tupleUniverseDef C t”

private theorem tupleSet_defines : ℒₛₑₜ-function₁[V] (tupleUniverse : V → V) via tupleSetDef :=
  .mk fun v => by simp [tupleSetDef,tupleUniverse_defines.iff,mem_ext_iff]

def carrierPresentationDef : SetTheorySemisentence 1 :=
  “C. !isNonempty C ∧
    (∃ N t u v codes, !isω N ∧ !prod.dfn t N N ∧ !prod.dfn u N t ∧ !prod.dfn v N u ∧
      !tupleSetDef codes v ∧ !isSubsetOf codes C) ∧
    (∃ D q, !prod.dfn D C C ∧ !OpenTuring.SetTheory.Graphs.functionGraph q D C ∧ !range.dfn D q) ∧
    (∃ D q, !tupleSetDef D C ∧ !OpenTuring.SetTheory.Graphs.functionGraph q D C ∧ !range.dfn D q) ∧
    ∀ S, !isNonempty S → ∃ a q dom, !IsOrdinal.dfn a ∧ !prod.dfn dom C a ∧
      !OpenTuring.SetTheory.Graphs.functionGraph q S dom ∧ !range.dfn S q”

theorem carrierPresentation_defines : ℒₛₑₜ-predicate[V] CarrierPresentation via carrierPresentationDef := by
  refine .mk fun v => ?_
  let C := v 0
  have law : CarrierPresentation C ↔ IsNonempty C ∧ formulaRecordTuples V ⊆ C ∧
      (∃ q ∈ (C ×ˢ C) ^ C, range q = C ×ˢ C) ∧ (∃ q ∈ tupleUniverse C ^ C, range q = tupleUniverse C) ∧
      ∀ S : V, IsNonempty S → ∃ a q : V, IsOrdinal a ∧ q ∈ S ^ (C ×ˢ a) ∧ range q = S := by
    constructor
    · intro h
      refine ⟨h.populated,h.records,h.square,h.words,fun S hs => ?_⟩
      obtain ⟨a,q,fn,onto⟩ := h.covers S hs
      exact ⟨a,q,a.ordinal,fn,onto⟩
    · rintro ⟨pop,small,square,words,covers⟩
      refine ⟨pop,small,square,words,fun S hs => ?_⟩
      obtain ⟨a,q,ord,fn,onto⟩ := covers S hs
      exact ⟨ord.toOrdinal,q,fn,onto⟩
  change carrierPresentationDef.Evalb v ↔ CarrierPresentation C
  rw [law]
  simp [carrierPresentationDef, isNonempty_def, isNonempty, ω.defined.iff, prod.defined.iff,
    Rew.q_subst, tupleSet_defines.iff, Subset.defined_isSubsetOf.iff, OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,
    range.defined.iff, IsOrdinal.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const, formulaRecordTuples, C, eq_comm]

theorem class_tuple_universe_val {B : V} [(ConstructiblePoint B)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : ConstructiblePoint B) :
    (tupleUniverse C).val = tupleUniverse C.val := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    exact (class_tuple_iff C ⟨z,class_mem (tupleUniverse C).property hz⟩).mp hz
  · intro hz
    exact (class_tuple_iff C ⟨z,tuple_in_class C hz⟩).mpr hz

theorem class_formula_record_tuples_val (B : V) [(ConstructiblePoint B)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    (formulaRecordTuples (ConstructiblePoint B)).val = formulaRecordTuples V := by
  simp only [formulaRecordTuples,class_tuple_universe_val,class_product_val,(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]

theorem rank_carrier_presentation (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {X : V} (carrier : X = cumulativeLevel (γ.succ : V))
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : CarrierPresentation (basePoint X) := by
  let C := basePoint X
  have small : (ω : ConstructiblePoint X) ⊆ C := by
    apply (TransitiveClass.subset_iff _ _).mpr
    rw [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]
    change (ω : V) ⊆ X
    rw [carrier]
    exact subset_trans naturals (OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt γ.lt_succ))
  have zero := small _ zero_mem_ω
  obtain ⟨q,fn,onto⟩ := RankStage.class_carrier_square C γ closed naturals carrier
  obtain ⟨tuples,tf,to'⟩ := carrier_enumerates_finite_sequences (base := X) γ closed naturals
    (by rw [← carrier]; exact base_in_class X)
  have root : (⟨cumulativeLevel (γ.succ : V),by rw [← carrier]; exact base_in_class X⟩ : ConstructiblePoint X) = C :=
    Subtype.ext carrier.symm
  rw [root] at tf to'
  refine ⟨⟨0,zero⟩,(TransitiveClass.subset_iff _ _).mpr ?_,⟨q,fn,onto⟩,tuple_chart_from_pairs zero small fn onto tf to',
    fun S populated => ?_⟩
  · rw [class_formula_record_tuples_val]
    exact carrier.symm ▸ rank_contains_formula_record_tuples γ closed naturals
  · obtain ⟨β,ord,member⟩ := S.property
    exact (all_stages_enumerable γ closed naturals carrier ord.toOrdinal).subset
      (fun x hx => (stages_transitive X ord.toOrdinal).transitive S.val member x.val hx) populated

end OpenTuring.SetTheory.RelativeHierarchy
