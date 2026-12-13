module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Classes.EndEmbeddingStages
public import OpenTuring.SetTheory.Forcing.Rank.Intermediate

@[expose] public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.SetTheory
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

theorem active_image_iff (F : M) (u : M) (a : V) : ActiveChild F u (f a) ↔
    ∃ b p : V, (⟨b,p⟩ₖ : V) ∈ a ∧ f p ∈ F ∧ u = f b := by
  constructor
  · rintro ⟨q,hq,entry⟩
    obtain ⟨t,ht,eq⟩ := (j.mem_image_iff _ a).mp entry
    have first : u = f (kpair.π₁ t) := by
      simpa only [kpair.π₁_kpair,←j.map_pi1] using congrArg kpair.π₁ eq
    have second : q = f (kpair.π₂ t) := by
      simpa only [kpair.π₂_kpair,←j.map_pi2] using congrArg kpair.π₂ eq
    subst u
    subst q
    exact ⟨_,_,(j.edge_iff a _ _).mp entry,hq,rfl⟩
  · rintro ⟨b,p,hit,hp,rfl⟩
    exact ⟨f p,hp,(j.edge_iff a b p).mpr hit⟩

theorem map_function_value {g A B x : V} (fn : g ∈ B ^ A) (hx : x ∈ A) :
    f (value g x) = value (f g) (f x) := by
  let := IsFunction.of_mem (j.map_function fn)
  exact (value_of_entry ((j.edge_iff g x _).mpr (function_value_entry fn hx))).symm

private theorem child_inside {F W a b : V} (tr : IsTransitive W) (ha : a ∈ W)
    (child : ActiveChild F b a) : b ∈ W := by
  obtain ⟨p,_,entry⟩ := child
  exact (OpenTuring.SetTheory.Graphs.pair_components_in tr (tr.transitive a ha _ entry)).1

/-- The checked valuation graph still satisfies its recursion equation
in the larger model; every child and weight of an old name is old. -/
theorem map_readsNames {F W g : V} (tr : IsTransitive W) (r : ReadsNames F W g) :
    ReadsNames (f F) (f W) (f g) := by
  have fn : g ∈ range g ^ W := r.2.1 ▸ isFunction_iff.mp r.1
  have mapped := j.map_function fn
  refine ⟨IsFunction.of_mem mapped,domain_eq_of_mem_function mapped,?_⟩
  intro x hx z
  obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x W).mp hx
  rw [← j.map_function_value fn ha,j.mem_image_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨b,active,rfl⟩ := (r.2.2 a ha u).mp hu
    obtain ⟨p,hp,entry⟩ := active
    exact ⟨f b,⟨f p,(j.mem_iff p F).mpr hp,(j.edge_iff a b p).mpr entry⟩,
      j.map_function_value fn (child_inside tr ha ⟨p,hp,entry⟩)⟩
  · rintro ⟨y,active,rfl⟩
    obtain ⟨b,p,entry,hp,rfl⟩ := (j.active_image_iff (f F) y a).mp active
    have child : ActiveChild F b a := ⟨p,(j.mem_iff _ _).mp hp,entry⟩
    exact ⟨value g b,(r.2.2 a ha _).mpr ⟨b,child,rfl⟩,(j.map_function_value fn (child_inside tr ha child)).symm⟩

theorem map_nameValue (F x : V) : f (nameValue F x) = nameValue (f F) (f x) := by
  obtain ⟨W,g,tr,hx,reads,same⟩ := (nameValue_iff F x _).mp rfl
  have fn : g ∈ range g ^ W := reads.2.1 ▸ isFunction_iff.mp reads.1
  exact (nameValue_iff _ _ _).mpr ⟨f W,f g,j.map_transitive tr,(j.mem_iff x W).mpr hx,j.map_readsNames tr reads,
    (congrArg f same).trans (j.map_function_value fn hx)⟩

/-- If the one used for check names is active, evaluating an embedded
check name returns the original ground element's image. The induction
uses a ground graph on a bounded transitive set, viewed in the target. -/
theorem value_check {F : M} {one : V} (active : f one ∈ F) (x : V) :
    nameValue F (f (checkName one x)) = f x := by
  let W := TransitiveClosure.transClosure ({x} : V)
  have tr : IsTransitive W := TransitiveClosure.isTransitive_transClosure
  have hx : x ∈ W := TransitiveClosure.self_subset_transClosure _ (mem_singleton_iff.mpr rfl)
  let c := checkName one
  have d : ℒₛₑₜ-function₁[V] c := checkName_definable one
  let g := functionGraphOver W c d
  have fn : g ∈ (repl c d W) ^ W := functionGraphOver_function W _ c d fun a ha => (repl_spec d).mpr ⟨a,ha,rfl⟩
  let := IsFunction.of_mem (j.map_function fn)
  have entry (a : V) (ha : a ∈ W) : value (f g) (f a) = f (c a) :=
    value_of_entry ((j.edge_iff g a _).mpr ((functionGraphOver_apply W c d _ _).mpr ⟨ha,rfl⟩))
  let P (a : M) := a ∈ f W → nameValue F (value (f g) a) = a
  have dP : ℒₛₑₜ-predicate[M] P := by
    have := nameValue_definable F
    unfold P
    definability
  have holds : ∀ a : M, P a := ground_induction P dP fun a ih ha => by
    obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff a W).mp ha
    change nameValue F (value (f g) (f b)) = f b
    rw [entry b hb]
    apply mem_ext_iff.mpr
    intro z
    rw [mem_nameValue,j.mem_image_iff]
    have at_child {u : V} (hu : u ∈ b) : nameValue F (f (c u)) = f u := by
      have inside := tr.transitive b hb u hu
      have ind := ih (f u) ((j.mem_iff u b).mpr hu) ((j.mem_iff u W).mpr inside)
      simpa only [entry u inside] using ind
    constructor
    · rintro ⟨t,child,rfl⟩
      obtain ⟨v,q,edge,_,rfl⟩ := (j.active_image_iff F t _).mp child
      obtain ⟨u,hu,eq⟩ := (checkName_entries one b _).mp edge
      obtain ⟨rfl,rfl⟩ := kpair_inj eq
      exact ⟨u,hu,at_child hu⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨f (c u),(j.active_image_iff F _ _).mpr ⟨c u,one,(checkName_entries one b _).mpr ⟨u,hu,rfl⟩,active,rfl⟩,(at_child hu).symm⟩
  simpa only [entry x hx] using holds (f x) ((j.mem_iff x W).mpr hx)

end OpenTuring.SetTheory.MembershipEndEmbedding
