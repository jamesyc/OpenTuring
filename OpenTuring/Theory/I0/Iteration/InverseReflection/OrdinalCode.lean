module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierTheta
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Reserve
public import OpenTuring.SetTheory.Rank.CarrierPairs
public import OpenTuring.SetTheory.Forcing.Extension

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Forcing OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Prewellorder presentation of an ordinal using a single subset of the
carrier. This lets the pointed hull retain an arbitrary index below Θ. -/
@[expose] def OrdinalParameter (C A o : V) : Prop :=
  IsOrdinal o ∧ ∃ p ∈ o ^ C, range p = o ∧ ∀ x ∈ C, ∀ y ∈ C,
    value p x ∈ value p y ↔ taggedPair (0 : V) 1 x y ∈ A

def ordinalParameterDef : SetTheorySemisentence 3 :=
  “C A o. !IsOrdinal.dfn o ∧ ∃ p z u, !OpenTuring.SetTheory.Graphs.functionGraph p o C ∧ !range.dfn o p ∧ !isEmpty z ∧
    !succ.dfn u z ∧ ∀ x ∈ C, ∀ y ∈ C, ∃ a b t, !value.dfn a p x ∧ !value.dfn b p y ∧
      !taggedPairDef t z u x y ∧ (a ∈ b ↔ t ∈ A)”

theorem ordinalParameter_defines : ℒₛₑₜ-relation₃[V] OrdinalParameter via ordinalParameterDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by
    simp [ordinalParameterDef,OrdinalParameter,IsOrdinal.defined.iff,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,
      empty.iff,succ.defined.iff,value.defined.iff,taggedPair_defines.iff,zero_def,eq_comm,
      (show SetTheory.succ (∅ : V) = 1 from rfl),Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem ordinalParameter_exists {C o p : V} (ord : IsOrdinal o) (fn : p ∈ o ^ C) (onto : range p = o)
    (packs : ∀ x ∈ C, ∀ y ∈ C, taggedPair (0 : V) 1 x y ∈ C) :
    ∃ A ⊆ C, OrdinalParameter C A o := by
  let rel := boundedRelationGraph C C (fun x y => value p x ∈ value p y) (by definability)
  let A := encodedRelation C 0 1 rel
  refine ⟨A,encodedRelation_subset _ _ _ _,ord,p,fn,onto,fun x hx y hy => ?_⟩
  rw [encodedRelation_reads SetTheory.one_ne_zero.symm (packs x hx y hy),boundedRelationGraph_reads]
  simp [hx,hy]

theorem ordinalParameter_unique {C A o u : V} (first : OrdinalParameter C A o) (second : OrdinalParameter C A u) : o = u := by
  let P := fun x y : V => taggedPair (0 : V) 1 x y ∈ A
  have d : ℒₛₑₜ-relation[V] P := by have := taggedPair_definable (0 : V) 1; unfold P; definability
  let r := boundedRelationGraph C C P d
  have code {b : V} (present : OrdinalParameter C A b) : CodesOrder C r b := by
    obtain ⟨ord,p,fn,onto,law⟩ := present
    letI := IsFunction.of_mem fn
    refine ⟨ord,p,fn,onto,fun x y a v xa yv => ?_⟩
    have left := (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair p x a).mp xa
    have right := (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair p y v).mp yv
    have hx := (mem_of_mem_functions fn left).1
    have hy := (mem_of_mem_functions fn right).1
    have eq := law x hx y hy
    rw [value_of_entry left,value_of_entry right] at eq
    exact boundedRelationGraph_reads.trans ((and_iff_right hx).trans ((and_iff_right hy).trans eq.symm))
  exact codesOrder_unique (code first) (code second)

private theorem map_tagged {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
    (l r A B : V) : j.toEmbedding (taggedPair l r A B) = taggedPair (j.toEmbedding l) (j.toEmbedding r) (j.toEmbedding A) (j.toEmbedding B) := by
  apply mem_ext_iff.mpr
  intro z
  rw [j.mem_image_iff,mem_taggedPair]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases mem_taggedPair.mp ha with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact .inl ⟨_,(j.mem_iff _ _).mpr hx,j.map_kpair _ _⟩
    · exact .inr ⟨_,(j.mem_iff _ _).mpr hx,j.map_kpair _ _⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff x A).mp hx
      exact ⟨_,mem_taggedPair.mpr (.inl ⟨u,hu,rfl⟩),(j.map_kpair _ _).symm⟩
    · obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff x B).mp hx
      exact ⟨_,mem_taggedPair.mpr (.inr ⟨u,hu,rfl⟩),(j.map_kpair _ _).symm⟩

theorem OrdinalParameter.map {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
    {C A o : V} (ord : OrdinalParameter C A o) : OrdinalParameter (j.toEmbedding C) (j.toEmbedding A) (j.toEmbedding o) := by
  let f := j.toEmbedding
  obtain ⟨ordered,p,fn,onto,code⟩ := ord
  have localFn := j.map_function fn
  have mappedRange : range (f p) = f o := by
    apply mem_ext_iff.mpr
    intro y
    rw [j.mem_image_iff]
    constructor
    · intro hr
      obtain ⟨x,e⟩ := mem_range_iff.mp hr
      obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x C).mp (mem_of_mem_functions localFn e).1
      obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff y o).mp (mem_of_mem_functions localFn e).2
      exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,e⟩ := mem_range_iff.mp (onto.symm ▸ hb)
      exact mem_range_of_kpair_mem ((j.edge_iff p a b).mpr e)
  refine ⟨j.map_ordinal _ ordered,f p,localFn,mappedRange,fun x hx y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x C).mp hx
  obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff y C).mp hy
  letI := IsFunction.of_mem localFn
  have valueEq (x : V) (h : x ∈ C) : value (f p) (f x) = f (value p x) := value_of_entry ((j.edge_iff _ _ _).mpr (function_value_entry fn h))
  have tag := map_tagged j (0 : V) 1 a b
  have zero : f (0 : V) = (0 : M) := j.map_numeral 0
  have one : f (1 : V) = (1 : M) := j.map_numeral 1
  change f (taggedPair (0 : V) 1 a b) = taggedPair (f 0) (f 1) (f a) (f b) at tag
  rw [zero,one] at tag
  rw [valueEq a ha,valueEq b hb,← tag,j.mem_iff,j.mem_iff]
  exact code a ha b hb

end OpenTuring.Theory.I0.Iteration.InverseReflection
