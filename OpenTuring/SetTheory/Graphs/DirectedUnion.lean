module
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Internal directed unions of function and injection graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem domain_mono {first second : V} (included : first ⊆ second) : domain first ⊆ domain second := by
  intro x member
  obtain ⟨y, edge⟩ := mem_domain_iff.mp member
  exact mem_domain_of_kpair_mem (included _ edge)

theorem range_mono {first second : V} (included : first ⊆ second) : range first ⊆ range second := by
  intro y member
  obtain ⟨x, edge⟩ := mem_range_iff.mp member
  exact mem_range_of_kpair_mem (included _ edge)

def DirectedGraphs (family : V) : Prop :=
  ∀ first ∈ family, ∀ second ∈ family, ∃ next ∈ family, first ⊆ next ∧ second ⊆ next

theorem directedGraphs_defined : ℒₛₑₜ-predicate[V] (DirectedGraphs : V → Prop) := by
  unfold DirectedGraphs
  definability

theorem member_subset_sUnion {family graph : V} (member : graph ∈ family) : graph ⊆ ⋃ˢ family :=
  fun _ edge => mem_sUnion_iff.mpr ⟨graph, member, edge⟩

theorem directed_union_isFunction {family : V} (functions : ∀ graph ∈ family, IsFunction graph)
    (directed : DirectedGraphs family) : IsFunction (⋃ˢ family) := by
  apply IsFunction.of_mem
  apply directed_union_function (D := domain (⋃ˢ family)) (Y := range (⋃ˢ family))
  · intro graph member
    let _ := functions graph member
    exact ⟨domain_mono (member_subset_sUnion member), mem_function_of_mem_function_of_subset
      (IsFunction.mem_function graph) (range_mono (member_subset_sUnion member))⟩
  · exact directed
  · intro x member
    obtain ⟨y, edge⟩ := mem_domain_iff.mp member
    obtain ⟨graph, graphIn, entry⟩ := mem_sUnion_iff.mp edge
    exact ⟨graph, graphIn, mem_domain_of_kpair_mem entry⟩

theorem directed_union_injective {family : V} (injections : ∀ graph ∈ family, Injective graph)
    (directed : DirectedGraphs family) : Injective (⋃ˢ family) := by
  intro a b y one two
  obtain ⟨first, firstIn, firstEdge⟩ := mem_sUnion_iff.mp one
  obtain ⟨second, secondIn, secondEdge⟩ := mem_sUnion_iff.mp two
  obtain ⟨next, nextIn, firstIncluded, secondIncluded⟩ := directed first firstIn second secondIn
  exact injections next nextIn a b y (firstIncluded _ firstEdge) (secondIncluded _ secondEdge)

end OpenTuring.SetTheory.Graphs
