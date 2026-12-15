module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Injections
public import OpenTuring.SetTheory.Membership.RelationGraph
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Internal injection operations from represented homogeneous relation
graphs. These proofs apply equally to strong and weak extensional theories. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E : V → V → Prop}

/-- Constructed internal homogeneous relation graphs, without extensionality
or unrestricted separation. Both NF and NFU supply this capability. -/
structure HomogeneousGraphs (E : V → V → Prop) : Prop where
  nonempty : Nonempty V
  pair_exists : Pairing E
  relationGraph_exists : ∀ {R : V → V → Prop},
    Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) →
    ∃ graph, RelationGraph E R graph

namespace HomogeneousGraphs
variable (model : HomogeneousGraphs E)
include model

theorem inverseGraph_exists (graph : V) : ∃ inverse, InverseGraph E graph inverse := by
  letI := model.nonempty
  have defined : Definable E (fun _ : Fin 2 => 0)
      (fun args => At E graph (args 1) (args 0)) := Definable.graph_parameter 1 0 rfl graph
  obtain ⟨inverse, spec⟩ := model.relationGraph_exists (R := fun x y => At E graph y x) defined
  refine ⟨inverse, fun p => (spec p).trans ?_⟩
  exact ⟨fun ⟨x, y, value, pair⟩ => ⟨y, x, value, pair⟩,
    fun ⟨x, y, value, pair⟩ => ⟨y, x, value, pair⟩⟩

theorem inverseBijection_exists {source target graph : V}
    (bijection : Bijection E source target graph) :
    ∃ inverse, InverseGraph E graph inverse ∧ Bijection E target source inverse := by
  obtain ⟨inverse, spec⟩ := model.inverseGraph_exists graph
  exact ⟨inverse, spec, bijection.inverse model.pair_exists spec⟩

end HomogeneousGraphs

namespace HomogeneousGraphs
variable (model : HomogeneousGraphs E)
include model

/-- The identity restricted to any set is an internal bijection. -/
theorem identity_bijection (source : V) : ∃ graph, Bijection E source source graph := by
  letI := model.nonempty
  let R : V → V → Prop := fun x y => E x source ∧ x = y
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (Definable.mem_parameter 0 source).and (Definable.eq 0 1 rfl)
  obtain ⟨graph, spec⟩ := model.relationGraph_exists defined
  refine ⟨graph, ⟨spec.functionOn model.pair_exists (fun x hx => ⟨x, hx, rfl⟩)
    (fun _ _ _ first second => first.2.symm.trans second.2) (fun _ _ h => h.1), ?_, ?_⟩, ?_⟩
  · intro x y value
    obtain ⟨hx, rfl⟩ := (spec.value model.pair_exists).mp value
    exact hx
  · intro x y z first second
    exact ((spec.value model.pair_exists).mp first).2.trans
      ((spec.value model.pair_exists).mp second).2.symm
  · intro y hy
    exact ⟨y, hy, (spec.value model.pair_exists).mpr ⟨hy, rfl⟩⟩

theorem injects_refl (source : V) : Injects E source source := by
  obtain ⟨graph, bijective⟩ := model.identity_bijection source
  exact ⟨graph, bijective.toInjection⟩

theorem injects_empty {empty : V} (emptySpec : Empty E empty) (target : V) :
    Injects E empty target := by
  obtain ⟨graph, bijective⟩ := model.identity_bijection empty
  exact ⟨graph, bijective.functionOn,
    fun x y value => (emptySpec y (bijective.into x y value)).elim, bijective.unique⟩

/-- Internal graphs compose by existential relational composition. -/
theorem injection_compose {source middle target first second : V}
    (left : Injection E source middle first) (right : Injection E middle target second) :
    ∃ graph, Injection E source target graph ∧
      ∀ x z, At E graph x z ↔ ∃ y, At E first x y ∧ At E second y z := by
  letI := model.nonempty
  let R : V → V → Prop := fun x z => ∃ y, At E first x y ∧ At E second y z
  have one : Definable E (fun _ : Fin 3 => 0)
      (fun args => At E first (args 1) (args 0)) := Definable.graph_parameter 1 0 rfl first
  have two : Definable E (fun _ : Fin 3 => 0)
      (fun args => At E second (args 0) (args 2)) := Definable.graph_parameter 0 2 rfl second
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (one.and two).ex_first
  obtain ⟨graph, spec⟩ := model.relationGraph_exists defined
  have total : ∀ x, E x source → ∃ z, R x z := by
    intro x hx
    obtain ⟨y, firstValue, _⟩ := left.functionOn.1 x hx
    obtain ⟨z, secondValue, _⟩ := right.functionOn.1 y (left.into x y firstValue)
    exact ⟨z, y, firstValue, secondValue⟩
  have unique : ∀ x y z, R x y → R x z → y = z := by
    rintro x y z ⟨a, ha, firstValue⟩ ⟨b, hb, secondValue⟩
    have same := left.value_unique ha hb
    subst b
    exact right.value_unique firstValue secondValue
  refine ⟨graph, ⟨spec.functionOn model.pair_exists total unique
    (by rintro x z ⟨y, value, _⟩; exact left.mem_source value), ?_, ?_⟩,
    fun _ _ => spec.value model.pair_exists⟩
  · intro x z value
    obtain ⟨y, _, secondValue⟩ := (spec.value model.pair_exists).mp value
    exact right.into y z secondValue
  · intro x y z firstValue secondValue
    obtain ⟨a, ha, ha'⟩ := (spec.value model.pair_exists).mp firstValue
    obtain ⟨b, hb, hb'⟩ := (spec.value model.pair_exists).mp secondValue
    have same := right.unique a b z ha' hb'
    subst b
    exact left.unique x y a ha hb

theorem injects_trans {a b c : V} (first : Injects E a b) (second : Injects E b c) : Injects E a c := by
  obtain ⟨f, hf⟩ := first
  obtain ⟨g, hg⟩ := second
  obtain ⟨h, valid, _⟩ := model.injection_compose hf hg
  exact ⟨h, valid⟩

theorem equinumerous_refl (source : V) : Equinumerous E source source :=
  model.identity_bijection source

theorem equinumerous_symm {source target : V} (same : Equinumerous E source target) :
    Equinumerous E target source := by
  obtain ⟨graph, bijective⟩ := same
  obtain ⟨inverse, _, valid⟩ := model.inverseBijection_exists bijective
  exact ⟨inverse, valid⟩

theorem equinumerous_trans {a b c : V} (first : Equinumerous E a b)
    (second : Equinumerous E b c) : Equinumerous E a c := by
  obtain ⟨f, hf⟩ := first
  obtain ⟨g, hg⟩ := second
  obtain ⟨h, valid, lookup⟩ := model.injection_compose hf.toInjection hg.toInjection
  refine ⟨h, valid, ?_⟩
  intro z hz
  obtain ⟨y, hy, yz⟩ := hg.onto z hz
  obtain ⟨x, hx, xy⟩ := hf.onto y hy
  exact ⟨x, hx, (lookup x z).mpr ⟨y, xy, yz⟩⟩


omit model in
/-- Enlarging the displayed codomain does not change an internal graph. -/
theorem injects_mono_target {source small large : V} (injection : Injects E source small)
    (included : ∀ y, E y small → E y large) : Injects E source large := by
  obtain ⟨graph, valid⟩ := injection
  exact ⟨graph, valid.functionOn, fun x y value => included y (valid.into x y value), valid.unique⟩

/-- Extend an internal injection by one fresh source point and one unused
point of its target. The enlarged graph is obtained by homogeneous comprehension. -/
theorem injection_extend {source target graph x y enlarged : V}
    (injection : Injection E source target graph) (fresh : ¬E x source)
    (member : E y target) (unused : ∀ z, ¬At E graph z y)
    (extension : Adjoin E source x enlarged) : Injects E enlarged target := by
  letI := model.nonempty
  let R : V → V → Prop := fun a b => At E graph a b ∨ (a = x ∧ b = y)
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (Definable.graph_parameter 0 1 rfl graph).or
      ((Definable.eq_parameter 0 x).and (Definable.eq_parameter 1 y))
  obtain ⟨newGraph, spec⟩ := model.relationGraph_exists defined
  have total : ∀ a, E a enlarged → ∃ b, R a b := by
    intro a ha
    rcases (extension a).mp ha with old | rfl
    · obtain ⟨b, value, _⟩ := injection.functionOn.1 a old
      exact ⟨b, .inl value⟩
    · exact ⟨y, .inr ⟨rfl, rfl⟩⟩
  have unique : ∀ a b c, R a b → R a c → b = c := by
    intro a b c first second
    rcases first with old | ⟨rfl, rfl⟩
    · rcases second with old' | ⟨rfl, rfl⟩
      · exact injection.value_unique old old'
      · exact (fresh (injection.mem_source old)).elim
    · rcases second with old | ⟨_, same⟩
      · exact (fresh (injection.mem_source old)).elim
      · exact same.symm
  have bounded : ∀ a b, R a b → E a enlarged := by
    intro a b relation
    rcases relation with old | ⟨rfl, _⟩
    · exact (extension a).mpr (.inl (injection.mem_source old))
    · exact (extension _).mpr (.inr rfl)
  refine ⟨newGraph, spec.functionOn model.pair_exists total unique bounded, ?_, ?_⟩
  · intro a b value
    rcases (spec.value model.pair_exists).mp value with old | ⟨_, rfl⟩
    · exact injection.into a b old
    · exact member
  · intro a b c first second
    rcases (spec.value model.pair_exists).mp first with old | ⟨rfl, rfl⟩
    · rcases (spec.value model.pair_exists).mp second with old' | ⟨rfl, rfl⟩
      · exact injection.unique a b c old old'
      · exact (unused a old).elim
    · rcases (spec.value model.pair_exists).mp second with old | ⟨same, _⟩
      · exact (unused b old).elim
      · exact same.symm

/-- Inclusion is witnessed by the restricted identity graph. -/
theorem injects_of_subset {source target : V} (included : ∀ x, E x source → E x target) :
    Injects E source target :=
  injects_mono_target (model.injects_refl source) included

/-- Comparability by internal injections survives adjoining one element,
without requiring extensionality, even for an already-present element. -/
theorem comparable_adjoin (old x enlarged : V)
    (ih : ∀ b, Injects E old b ∨ Injects E b old) (extension : Adjoin E old x enlarged) :
    ∀ b, Injects E enlarged b ∨ Injects E b enlarged := by
  classical
  intro b
  have included : ∀ y, E y old → E y enlarged := fun y hy => (extension y).mpr (.inl hy)
  by_cases member : E x old
  · have reverse : Subset E enlarged old := by
      intro y hy
      rcases (extension y).mp hy with old | rfl
      · exact old
      · exact member
    rcases ih b with forward | backward
    · exact .inl (model.injects_trans (model.injects_of_subset reverse) forward)
    · exact .inr (HomogeneousGraphs.injects_mono_target backward included)
  · rcases ih b with forward | backward
    · obtain ⟨graph, injection⟩ := forward
      by_cases missing : ∃ y, E y b ∧ ∀ z, ¬At E graph z y
      · obtain ⟨y, hy, unused⟩ := missing
        exact .inl (model.injection_extend injection member hy unused extension)
      · have onto : ∀ y, E y b → ∃ z, E z old ∧ At E graph z y := by
          intro y hy
          apply Classical.byContradiction
          intro noPreimage
          apply missing
          exact ⟨y, hy, fun z value => noPreimage ⟨z, injection.mem_source value, value⟩⟩
        obtain ⟨inverse, _, reversed⟩ := model.inverseBijection_exists ⟨injection, onto⟩
        exact .inr (HomogeneousGraphs.injects_mono_target ⟨inverse, reversed.toInjection⟩ included)
    · exact .inr (HomogeneousGraphs.injects_mono_target backward included)

end HomogeneousGraphs
end OpenTuring.Theory.NF
