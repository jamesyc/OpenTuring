module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Forcing.NameEquality

public section
namespace OpenTuring.SetTheory.Forcing

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (pair_components_in)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Internal membership induction is available even if the ground
model's membership relation is ill-founded in the metatheory. -/
theorem ground_induction (A : V → Prop) (defined : ℒₛₑₜ-predicate[V] A)
    (step : ∀ x, (∀ y ∈ x, A y) → A x) (x : V) : A x := by
  by_contra miss
  let S := TransitiveClosure.transClosure ({x} : V)
  let bad := sep S (fun y => ¬A y) (by definability)
  have read (y : V) : y ∈ bad ↔ y ∈ S ∧ ¬A y := mem_sep_iff
  have root : x ∈ S := TransitiveClosure.self_subset_transClosure _ (mem_singleton_iff.mpr rfl)
  let : IsNonempty bad := ⟨x,(read x).mpr ⟨root,miss⟩⟩
  obtain ⟨t,ht,least⟩ := foundation bad
  obtain ⟨present,no⟩ := (read t).mp ht
  apply no (step t ?_)
  intro y hy
  by_contra fails
  have trans : IsTransitive S := TransitiveClosure.isTransitive_transClosure
  exact least y ((read y).mpr ⟨trans.transitive t present y hy,fails⟩) hy

private def CheckStep (one : V) (R : V → V → Prop) (x t : V) : Prop :=
  (∀ y ∈ x, ∃ u, R y u ∧ (⟨u,one⟩ₖ : V) ∈ t) ∧
  (∀ z ∈ t, ∃ y ∈ x, ∃ u, R y u ∧ z = (⟨u,one⟩ₖ : V))

private theorem CheckStep.mono {one x t : V} {R S : V → V → Prop}
    (imp : ∀ a b, R a b → S a b) (original : CheckStep one R x t) : CheckStep one S x t := by
  constructor
  · intro y hy
    obtain ⟨u,rel,mem⟩ := original.1 y hy
    exact ⟨u,imp y u rel,mem⟩
  · intro z hz
    obtain ⟨y,hy,u,rel,eq⟩ := original.2 z hz
    exact ⟨y,hy,u,imp y u rel,eq⟩

def Checks (one x t : V) : Prop := ∃ graph : V, (⟨x,t⟩ₖ : V) ∈ graph ∧
  ∀ a b, (⟨a,b⟩ₖ : V) ∈ graph → CheckStep one (fun u v => (⟨u,v⟩ₖ : V) ∈ graph) a b

def checksDef : SetTheorySemisentence 3 :=
  “one x t. ∃ G, (∃ p ∈ G, !kpair.dfn p x t) ∧ ∀ a b, (∃ p ∈ G, !kpair.dfn p a b) →
    (∀ y ∈ a, ∃ u, (∃ p ∈ G, !kpair.dfn p y u) ∧ ∃ p ∈ b, !kpair.dfn p u one) ∧
    (∀ z ∈ b, ∃ y ∈ a, ∃ u, (∃ p ∈ G, !kpair.dfn p y u) ∧ !kpair.dfn z u one)”

theorem checks_defines : ℒₛₑₜ-relation₃[V] Checks via checksDef := .mk fun v => by
  simp [checksDef,Checks,CheckStep,kpair.defined.iff,Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def]

private theorem checks_unfold {one x t : V} (h : Checks one x t) : CheckStep one (Checks one) x t := by
  obtain ⟨g,present,law⟩ := h
  exact CheckStep.mono (fun a b entry => ⟨g,entry,law⟩) (law x t present)

private theorem checks_intro {one x t : V} (step : CheckStep one (Checks one) x t) : Checks one x t := by
  let S := TransitiveClosure.transClosure ({x,t} : V)
  have trans : IsTransitive S := TransitiveClosure.isTransitive_transClosure
  let R (a b : V) := Checks one a b ∨ (a = x ∧ b = t)
  have defined : ℒₛₑₜ-relation[V] R := by
    have := (checks_defines (V := V)).to_definable
    unfold R
    definability
  let g := OpenTuring.SetTheory.Graphs.boundedRelationGraph S S R defined
  have introPair {a b : V} (ha : a ∈ S) (hb : b ∈ S) (h : Checks one a b) :
      (⟨a,b⟩ₖ : V) ∈ g := OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads.mpr ⟨ha,hb,.inl h⟩
  have hx := TransitiveClosure.self_subset_transClosure (x := ({x,t} : V)) x (by simp)
  have ht := TransitiveClosure.self_subset_transClosure (x := ({x,t} : V)) t (by simp)
  refine ⟨g,OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads.mpr ⟨hx,ht,.inr ⟨rfl,rfl⟩⟩,fun a b hit => ?_⟩
  obtain ⟨ha,hb,law⟩ := OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads.mp hit
  have localStep : CheckStep one (Checks one) a b := by
    rcases law with old | ⟨rfl,rfl⟩
    · exact checks_unfold old
    · exact step
  constructor
  · intro y hy
    obtain ⟨u,rec,entry⟩ := localStep.1 y hy
    exact ⟨u,introPair (trans.transitive a ha y hy) (pair_components_in trans (trans.transitive b hb _ entry)).1 rec,entry⟩
  · intro z hz
    obtain ⟨y,hy,u,rec,rfl⟩ := localStep.2 z hz
    exact ⟨y,hy,u,introPair (trans.transitive a ha y hy) (pair_components_in trans (trans.transitive b hb _ hz)).1 rec,rfl⟩

private theorem check_exists_unique (one x : V) : ∃! t, Checks one x t := by
  have d := (checks_defines (V := V)).to_definable
  apply ground_induction (fun a => ∃! t, Checks one a t) (by definability) _ x
  intro a previous
  obtain ⟨images,represented⟩ := replacement_rel_exists_of_mem_existsUnique a (Checks one) previous (by definability)
  let t := repl (fun u : V => (⟨u,one⟩ₖ : V)) (by definability) images
  have builds : Checks one a t := by
    apply checks_intro
    constructor
    · intro y hy
      obtain ⟨u,old,_⟩ := previous y hy
      exact ⟨u,old,(repl_spec _).mpr ⟨u,(represented u).mpr ⟨y,hy,old⟩,rfl⟩⟩
    · intro z hz
      obtain ⟨u,hu,rfl⟩ := (repl_spec _).mp hz
      obtain ⟨y,hy,old⟩ := (represented u).mp hu
      exact ⟨y,hy,u,old,rfl⟩
  have subset {u v : V} (hu : Checks one a u) (hv : Checks one a v) : u ⊆ v := by
    intro z hz
    obtain ⟨y,hy,u',old,rfl⟩ := (checks_unfold hu).2 z hz
    obtain ⟨v',other,hit⟩ := (checks_unfold hv).1 y hy
    exact ((previous y hy).unique other old) ▸ hit
  exact ⟨t,builds,fun u other => subset_antisymm (subset other builds) (subset builds other)⟩

/-- Canonical ground name, constructed by internal membership induction
and Replacement. Its weight is the designated top condition. -/
noncomputable def checkName (one x : V) : V := Classical.choose! (check_exists_unique one x)

theorem checkName_iff (one x t : V) : t = checkName one x ↔ Checks one x t :=
  Classical.choose!_eq_iff_right (check_exists_unique one x)

theorem checkName_definable (one : V) : ℒₛₑₜ-function₁[V] (checkName one) := by
  have d := (checks_defines (V := V)).to_definable
  have g : ℒₛₑₜ-relation[V] (fun t x => Checks one x t) := by definability
  exact g.of_iff fun v => checkName_iff one (v 1) (v 0)

theorem checkName_entries (one x z : V) : z ∈ checkName one x ↔ ∃ y ∈ x, z = (⟨checkName one y,one⟩ₖ : V) := by
  have step := checks_unfold ((checkName_iff one x _).mp rfl)
  constructor
  · intro hz
    obtain ⟨y,hy,u,rec,rfl⟩ := step.2 z hz
    exact ⟨y,hy,by rw [(checkName_iff one y u).mpr rec]⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,rec,entry⟩ := step.1 y hy
    exact (checkName_iff one y u).mpr rec ▸ entry

end OpenTuring.SetTheory.Forcing
