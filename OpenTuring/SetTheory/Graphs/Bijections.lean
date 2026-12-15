module
public import OpenTuring.SetTheory.Membership.Bijection
public import OpenTuring.SetTheory.Membership.FoundationGraphs
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! Actual represented bijections in a set model. This specializes the
membership-only bijection predicate and constructs identity, inverse, and
composite graphs using the host's existing represented graph operations. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

abbrev Bijection (source target graph : V) : Prop :=
  OpenTuring.SetTheory.Membership.Bijection (fun x y : V => x ∈ y) source target graph

theorem bijection_iff {source target graph : V} : Bijection source target graph ↔
    graph ∈ target ^ source ∧ Injective graph ∧ range graph = target := by
  constructor
  · intro map
    have function : graph ∈ target ^ source := by
      apply mem_function.intro
      · intro p member
        obtain ⟨x,y,inside,pair⟩ := map.functionOn.2 p member
        rw [OpenTuring.SetTheory.Arithmetic.orderedPair_iff] at pair
        subst p
        exact mem_prod_iff.mpr ⟨x,inside,y,
          map.into x y ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mpr member),rfl⟩
      · intro x inside
        obtain ⟨y,edge,unique⟩ := map.functionOn.1 x inside
        exact ⟨y,(OpenTuring.SetTheory.Arithmetic.at_iff ..).mp edge,
          fun z other => unique z ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mpr other)⟩
    refine ⟨function,?_,mem_ext_iff.mpr fun y => ?_⟩
    · intro x z y first second
      exact map.unique x z y ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mpr first)
        ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mpr second)
    · constructor
      · intro inside
        obtain ⟨x,edge⟩ := mem_range_iff.mp inside
        exact (mem_of_mem_functions function edge).2
      · intro inside
        obtain ⟨x,_,edge⟩ := map.onto y inside
        exact mem_range_iff.mpr ⟨x,(OpenTuring.SetTheory.Arithmetic.at_iff ..).mp edge⟩
  · rintro ⟨function,injection,onto⟩
    refine ⟨⟨(OpenTuring.SetTheory.Arithmetic.functionOn_iff ..).mpr
      ⟨IsFunction.of_mem function,domain_eq_of_mem_function function⟩,?_,?_⟩,?_⟩
    · intro x y edge
      exact (mem_of_mem_functions function ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mp edge)).2
    · intro x z y first second
      exact injection x z y ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mp first)
        ((OpenTuring.SetTheory.Arithmetic.at_iff ..).mp second)
    · intro y inside
      obtain ⟨x,edge⟩ := mem_range_iff.mp (onto.symm ▸ inside)
      exact ⟨x,(mem_of_mem_functions function edge).1,
        (OpenTuring.SetTheory.Arithmetic.at_iff ..).mpr edge⟩

theorem bijection_defined : ℒₛₑₜ-relation₃[V] (Bijection : V → V → V → Prop) := by
  have defined : ℒₛₑₜ-relation₃[V] (fun source target graph : V =>
      graph ∈ target ^ source ∧ Injective graph ∧ range graph = target) := by definability
  exact defined.of_iff fun _ => bijection_iff

namespace Bijection

theorem function {source target graph : V} (map : Bijection source target graph) :
    graph ∈ target ^ source := (bijection_iff.mp map).1

theorem injective {source target graph : V} (map : Bijection source target graph) :
    Injective graph := (bijection_iff.mp map).2.1

theorem range_eq {source target graph : V} (map : Bijection source target graph) :
    range graph = target := (bijection_iff.mp map).2.2

theorem identity (source : V) : Bijection source source (SetTheory.identity source) := by
  apply bijection_iff.mpr
  refine ⟨identity_mem_function source,identity_injective source,mem_ext_iff.mpr fun x => ?_⟩
  simp only [mem_range_iff,kpair_mem_identity_iff]
  exact ⟨fun ⟨y,inside,same⟩ => same ▸ inside,fun inside => ⟨x,inside,rfl⟩⟩

theorem reverse {source target graph : V} (map : Bijection source target graph) :
    Bijection target source (reverseGraph graph) := by
  have dom := domain_eq_of_mem_function map.function
  apply bijection_iff.mpr
  refine ⟨?_,reverseGraph_injective (IsFunction.of_mem map.function),?_⟩
  · simpa only [dom,map.range_eq] using reverseGraph_function map.injective
  · rw [range_reverseGraph,dom]

theorem compose {source middle target first second : V}
    (one : Bijection source middle first) (two : Bijection middle target second) :
    Bijection source target (SetTheory.compose first second) := by
  apply bijection_iff.mpr
  refine ⟨compose_function one.function two.function,compose_injective one.injective two.injective,?_⟩
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro member
    obtain ⟨x,edge⟩ := mem_range_iff.mp member
    exact (mem_of_mem_functions (compose_function one.function two.function) edge).2
  · intro member
    obtain ⟨z,secondEdge⟩ := mem_range_iff.mp (two.range_eq.symm ▸ member)
    obtain ⟨x,firstEdge⟩ := mem_range_iff.mp
      (one.range_eq.symm ▸ (mem_of_mem_functions two.function secondEdge).1)
    exact mem_range_iff.mpr ⟨x,kpair_mem_compose_iff.mpr ⟨z,firstEdge,secondEdge⟩⟩

end Bijection
end OpenTuring.SetTheory.Graphs
