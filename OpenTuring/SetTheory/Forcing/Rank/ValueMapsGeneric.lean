module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Forcing.EvaluationGraph
public import OpenTuring.SetTheory.Forcing.Rank.ValueMaps

@[expose] public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

include topIn top in
theorem intermediateEmbedding_check (j : MembershipEndEmbedding V M) {F : M}
    (filter : ∀ z : M, z ∈ F ↔ ∃ p : V, G.holds p ∧ z = j.toEmbedding p) (x : V) :
    (intermediateEmbedding trans G refl j filter).toEmbedding (check trans G refl one x) = j.toEmbedding x := by
  obtain ⟨p,hp⟩ := G.inhabited
  have active := (filter (j.toEmbedding one)).mpr ⟨one,G.weakens hp topIn (top p (G.condition _ hp)),rfl⟩
  exact (intermediateEmbedding_mk trans G refl j filter (checkName one x)).trans (j.value_check active x)

/-- Evaluating checked ground names at the internal set coding the
generic filter recovers their quotient values. The evaluation graph
on a transitive set of names is itself a recursion certificate. -/
theorem nameValue_generic {F : GenericExtension trans G refl}
    (filter : ∀ z, z ∈ F ↔ ∃ p : V, G.holds p ∧ z = check trans G refl one p) (x : V) :
    letI := generic_extension_zf trans G refl topIn top
    nameValue F (check trans G refl one x) = (genericNameModel trans G refl).val x := by
  let := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  let B := TransitiveClosure.transClosure ({x} : V)
  have tr : IsTransitive B := TransitiveClosure.isTransitive_transClosure
  have hx : x ∈ B := TransitiveClosure.self_subset_transClosure _ (mem_singleton_iff.mpr rfl)
  obtain ⟨g,fn,_,edges⟩ := evaluation_graph_values trans G refl topIn top B
  let := IsFunction.of_mem fn
  have val (u : V) (hu : u ∈ B) : value g (f u) = N.val u := value_of_entry (edges u hu)
  have codes (p : V) : f p ∈ F ↔ G.holds p := by
    refine ⟨fun h => ?_,fun hp => (filter _).mpr ⟨p,hp,rfl⟩⟩
    obtain ⟨q,hq,same⟩ := (filter _).mp h
    exact (j.toEmbedding.injective same).symm ▸ hq
  have reads : ReadsNames F (f B) g := by
    refine ⟨IsFunction.of_mem fn,domain_eq_of_mem_function fn,?_⟩
    intro a ha z
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff a B).mp ha
    rw [val u hu,N.members]
    constructor
    · rintro ⟨b,p,entry,hp,rfl⟩
      have hb := (OpenTuring.SetTheory.Graphs.pair_components_in tr (tr.transitive u hu _ entry)).1
      exact ⟨f b,(j.active_image_iff F _ _).mpr ⟨b,p,entry,(codes p).mpr hp,rfl⟩,(val b hb).symm⟩
    · rintro ⟨y,child,rfl⟩
      obtain ⟨b,p,entry,hp,rfl⟩ := (j.active_image_iff F y u).mp child
      have hb := (OpenTuring.SetTheory.Graphs.pair_components_in tr (tr.transitive u hu _ entry)).1
      exact ⟨b,p,entry,(codes p).mp hp,(val b hb).symm⟩
  exact ((nameValue_iff F (f x) (N.val x)).mpr
    ⟨f B,g,j.map_transitive tr,(j.mem_iff x B).mpr hx,reads,(val x hx).symm⟩).symm

end OpenTuring.SetTheory.Forcing
