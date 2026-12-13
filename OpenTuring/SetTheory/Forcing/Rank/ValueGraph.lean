module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Coding.ElementarySets
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Forcing.Rank.Projection

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.RankStage

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined cumulativeLevel_covers mem_cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def ActiveChild (F y x : V) : Prop := ∃ p ∈ F, (⟨y,p⟩ₖ : V) ∈ x

theorem activeChild_definable (F : V) : ℒₛₑₜ-relation[V] (ActiveChild F) := by
  unfold ActiveChild
  definability

theorem activeChild_wellFounded (W F : V) : InternallyWellFounded W (ActiveChild F) := by
  intro A _ pop
  obtain ⟨a,ha⟩ := pop.nonempty
  obtain ⟨α,rank⟩ := cumulativeLevel_covers a
  let contains (i : V) := ∃ x ∈ A, x ∈ cumulativeLevel i
  have d : ℒₛₑₜ-predicate[V] contains := by
    have := cumulativeLevel_defined (V := V)
    unfold contains
    definability
  obtain ⟨i,⟨x,hx,atLevel⟩,least⟩ := exists_minimal contains d ⟨α,a,ha,rank⟩
  obtain ⟨b,bi,below⟩ := (mem_cumulativeLevel i).mp atLevel
  let β := (i.ordinal.of_mem bi).toOrdinal
  refine ⟨x,hx,fun y hy ⟨p,_,entry⟩ => ?_⟩
  have small : y ∈ cumulativeLevel b := (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive β) (below _ entry)).1
  exact (not_lt_of_ge (least β ⟨y,hy,small⟩)) (show β < i from bi)

/-- A collapse graph for the active entries of each name in a transitive set. -/
@[expose] def ReadsNames (F W g : V) : Prop :=
  IsFunction g ∧ domain g = W ∧ ∀ x ∈ W, ∀ z : V,
    z ∈ value g x ↔ ∃ y : V, ActiveChild F y x ∧ z = value g y

theorem name_value_graph (W F : V) (tr : IsTransitive W) : ∃ g, ReadsNames F W g := by
  obtain ⟨g,attempt,dom⟩ := collapse_attempt_exists W (ActiveChild F) (activeChild_definable F) (activeChild_wellFounded W F)
  letI := attempt.function
  have entry (y : V) (hy : y ∈ W) : (⟨y,value g y⟩ₖ : V) ∈ g :=
    function_value_entry (IsFunction.mem_function g) (dom.symm ▸ hy)
  refine ⟨g,attempt.function,dom,fun x hx z => (attempt.equation x _ (entry x hx) z).trans ?_⟩
  constructor
  · rintro ⟨y,_,⟨p,hp,hit⟩,atZ⟩
    exact ⟨y,⟨p,hp,hit⟩,(value_of_entry atZ).symm⟩
  · rintro ⟨y,⟨p,hp,hit⟩,rfl⟩
    have hy := (pair_components_in tr (tr.transitive x hx _ hit)).1
    exact ⟨y,hy,⟨p,hp,hit⟩,entry y hy⟩

private theorem ReadsNames.attempt {F W B g : V} (r : ReadsNames F W g) (tr : IsTransitive W)
    (sub : W ⊆ B) : Attempt B (ActiveChild F) g := by
  letI := r.1
  have inside {x y : V} (hx : x ∈ W) (hit : ActiveChild F y x) : y ∈ W := by
    obtain ⟨p,_,entry⟩ := hit
    exact (pair_components_in tr (tr.transitive x hx _ entry)).1
  refine ⟨r.1,r.2.1.symm ▸ sub,fun x hx p _ hp => r.2.1.symm ▸ inside (r.2.1 ▸ hx) hp,?_⟩
  intro x y edge z
  have hx := r.2.1 ▸ mem_domain_of_kpair_mem edge
  rw [← value_of_entry edge,r.2.2 x hx z]
  constructor
  · rintro ⟨p,hit,rfl⟩
    have hp := inside hx hit
    exact ⟨p,sub p hp,hit,function_value_entry (IsFunction.mem_function g) (r.2.1.symm ▸ hp)⟩
  · rintro ⟨p,_,hit,atZ⟩
    exact ⟨p,hit,(value_of_entry atZ).symm⟩

theorem ReadsNames.agree {F W S g h : V} (r : ReadsNames F W g) (t : ReadsNames F S h)
    (wt : IsTransitive W) (st : IsTransitive S) {x : V} (hw : x ∈ W) (hs : x ∈ S) :
    value g x = value h x := by
  let B := W ∪ S
  have left : W ⊆ B := fun _ h => mem_union_iff.mpr (.inl h)
  have right : S ⊆ B := fun _ h => mem_union_iff.mpr (.inr h)
  letI := r.1
  letI := t.1
  exact (r.attempt wt left).agree (activeChild_wellFounded B F) (t.attempt st right)
    (function_value_entry (IsFunction.mem_function g) (r.2.1.symm ▸ hw))
    (function_value_entry (IsFunction.mem_function h) (t.2.1.symm ▸ hs))

/-- Valuation is uniform over all bounded collapse graphs. The ambient
model can use Separation with this definition when comparing two names. -/
@[expose] def Valued (F x z : V) : Prop :=
  ∃ W g : V, IsTransitive W ∧ x ∈ W ∧ ReadsNames F W g ∧ z = value g x

theorem valued_definable (F : V) : ℒₛₑₜ-relation[V] (Valued F) := by
  let := activeChild_definable F
  unfold Valued ReadsNames
  definability

private theorem unique_value (F x : V) : ∃! z, Valued F x z := by
  let W := TransitiveClosure.transClosure ({x} : V)
  have wt : IsTransitive W := TransitiveClosure.isTransitive_transClosure
  have hw : x ∈ W := TransitiveClosure.self_subset_transClosure _ (mem_singleton_iff.mpr rfl)
  obtain ⟨g,r⟩ := name_value_graph W F wt
  exact ⟨value g x,⟨W,g,wt,hw,r,rfl⟩,fun _ ⟨_,_,st,hs,t,eq⟩ => eq.trans (t.agree r st wt hs hw)⟩

noncomputable def nameValue (F x : V) : V := Classical.choose! (unique_value F x)

theorem nameValue_iff (F x z : V) : z = nameValue F x ↔ Valued F x z :=
  Classical.choose!_eq_iff_right (unique_value F x)

theorem nameValue_definable (F : V) : ℒₛₑₜ-function₁[V] (nameValue F) := by
  have d : ℒₛₑₜ-relation[V] (fun z x => Valued F x z) := (valued_definable F).retraction ![1,0]
  exact d.of_iff fun v => nameValue_iff F (v 1) (v 0)

theorem mem_nameValue (F x z : V) :
    z ∈ nameValue F x ↔ ∃ y : V, ActiveChild F y x ∧ z = nameValue F y := by
  obtain ⟨W,g,tr,hx,r,eq⟩ := (nameValue_iff F x _).mp rfl
  have childEq {y : V} (hit : ActiveChild F y x) : value g y = nameValue F y := by
    obtain ⟨p,_,entry⟩ := hit
    exact (nameValue_iff F y _).mpr ⟨W,g,tr,(pair_components_in tr (tr.transitive x hx _ entry)).1,r,rfl⟩
  rw [eq,r.2.2 x hx z]
  exact exists_congr fun y => and_congr_right fun hit => by rw [childEq hit]

end OpenTuring.SetTheory.Forcing
