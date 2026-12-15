module
public import OpenTuring.SetTheory.Actions.FixedPoints
public import OpenTuring.SetTheory.Graphs.RelationImages
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! Represented permutations, using the existing function, injection,
composition, identity, and relation-reversal operations. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

structure Permutation (carrier graph : V) : Prop where
  function : graph ∈ carrier ^ carrier
  injective : Injective graph
  onto : range graph = carrier

theorem permutation_defined : ℒₛₑₜ-relation[V] (Permutation : V → V → Prop) := by
  have equivalent : ∀ carrier graph : V, Permutation carrier graph ↔
      graph ∈ carrier ^ carrier ∧ Injective graph ∧ range graph = carrier :=
    fun _ _ => ⟨fun p => ⟨p.function, p.injective, p.onto⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  have defined : ℒₛₑₜ-relation[V] (fun carrier graph : V =>
      graph ∈ carrier ^ carrier ∧ Injective graph ∧ range graph = carrier) := by definability
  exact defined.of_iff fun v => equivalent (v 0) (v 1)

namespace Permutation

theorem domain_eq {carrier graph : V} (permutation : Permutation carrier graph) : domain graph = carrier :=
  domain_eq_of_mem_function permutation.function

theorem identity (carrier : V) : Permutation carrier (SetTheory.identity carrier) := by
  refine ⟨identity_mem_function carrier, identity_injective carrier, ?_⟩
  apply mem_ext_iff.mpr
  intro point
  simp only [mem_range_iff, kpair_mem_identity_iff]
  exact ⟨fun ⟨x, member, same⟩ => same ▸ member, fun member => ⟨point, member, rfl⟩⟩

theorem reverse {carrier graph : V} (permutation : Permutation carrier graph) :
    Permutation carrier (reverseGraph graph) := by
  refine ⟨?_, reverseGraph_injective (IsFunction.of_mem permutation.function), ?_⟩
  · simpa only [permutation.domain_eq, permutation.onto] using reverseGraph_function permutation.injective
  · rw [range_reverseGraph, permutation.domain_eq]

theorem compose {carrier first second : V} (one : Permutation carrier first) (two : Permutation carrier second) :
    Permutation carrier (SetTheory.compose first second) := by
  refine ⟨compose_function one.function two.function, compose_injective one.injective two.injective, ?_⟩
  apply mem_ext_iff.mpr
  intro target
  constructor
  · intro member
    obtain ⟨source, edge⟩ := mem_range_iff.mp member
    exact (mem_of_mem_functions (compose_function one.function two.function) edge).2
  · intro member
    obtain ⟨middle, secondEdge⟩ := mem_range_iff.mp (two.onto.symm ▸ member)
    obtain ⟨source, firstEdge⟩ := mem_range_iff.mp (one.onto.symm ▸ (mem_of_mem_functions two.function secondEdge).1)
    exact mem_range_iff.mpr ⟨source, kpair_mem_compose_iff.mpr ⟨middle, firstEdge, secondEdge⟩⟩

theorem identity_compose {carrier graph : V} (permutation : Permutation carrier graph) :
    SetTheory.compose (SetTheory.identity carrier) graph = graph := by
  apply function_ext ((identity carrier).compose permutation).function permutation.function
  intro x _ y _ edge
  obtain ⟨middle, first, second⟩ := kpair_mem_compose_iff.mp edge
  exact (kpair_mem_identity_iff.mp first).2.symm ▸ second

theorem compose_identity {carrier graph : V} (permutation : Permutation carrier graph) :
    SetTheory.compose graph (SetTheory.identity carrier) = graph := by
  apply function_ext (permutation.compose (identity carrier)).function permutation.function
  intro x _ y _ edge
  obtain ⟨middle, first, second⟩ := kpair_mem_compose_iff.mp edge
  exact (kpair_mem_identity_iff.mp second).2 ▸ first

theorem compose_reverse {carrier graph : V} (permutation : Permutation carrier graph) :
    SetTheory.compose graph (reverseGraph graph) = SetTheory.identity carrier := by
  apply function_ext (permutation.compose permutation.reverse).function (identity carrier).function
  intro x inside y _ edge
  obtain ⟨middle, first, second⟩ := kpair_mem_compose_iff.mp edge
  exact kpair_mem_identity_iff.mpr ⟨inside, permutation.injective x y middle first (reverseGraph_entry.mp second)⟩

theorem reverse_compose {carrier graph : V} (permutation : Permutation carrier graph) :
    SetTheory.compose (reverseGraph graph) graph = SetTheory.identity carrier := by
  have identity := permutation.reverse.compose_reverse
  rwa [reverseGraph_involution (IsFunction.of_mem permutation.function)] at identity

theorem compose_assoc {carrier first second third : V}
    (one : Permutation carrier first) (two : Permutation carrier second) (three : Permutation carrier third) :
    SetTheory.compose (SetTheory.compose first second) third = SetTheory.compose first (SetTheory.compose second third) := by
  apply function_ext ((one.compose two).compose three).function (one.compose (two.compose three)).function
  intro x _ z _ edge
  obtain ⟨middle, before, last⟩ := kpair_mem_compose_iff.mp edge
  obtain ⟨y, firstEdge, secondEdge⟩ := kpair_mem_compose_iff.mp before
  exact kpair_mem_compose_iff.mpr ⟨y, firstEdge, kpair_mem_compose_iff.mpr ⟨middle, secondEdge, last⟩⟩

theorem image_reverse_image {carrier graph source : V} (permutation : Permutation carrier graph)
    (included : source ⊆ carrier) : image (reverseGraph graph) (image graph source) = source := by
  rw [← relationImage_compose, permutation.compose_reverse, relationImage_identity included]

theorem image_subset {carrier graph source : V} (permutation : Permutation carrier graph) :
    image graph source ⊆ carrier := permutation.onto ▸ relationImage_subset_range graph source

end Permutation

theorem Fixes.compose {first second points : V} (one : Fixes first points) (two : Fixes second points) :
    Fixes (SetTheory.compose first second) points :=
  fun point member => kpair_mem_compose_iff.mpr ⟨point, one point member, two point member⟩

end OpenTuring.SetTheory.Actions
