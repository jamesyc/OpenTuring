module
public import OpenTuring.SetTheory.Actions.GroupActions
public import OpenTuring.SetTheory.Graphs.DefinableGraphs

/-! A definable action on a represented carrier yields actual permutation
graphs by the existing parameterGraph construction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem GroupAction.permutationGraph {carrier family objects : V} {act : V → V → V}
    (action : GroupAction carrier family (fun object => object ∈ objects) act)
    (group : PermutationFamily carrier family) (defined : ℒₛₑₜ-function₂[V] act)
    {graph : V} (member : graph ∈ family) : Permutation objects (parameterGraph act defined objects graph) := by
  have function := parameterGraph_function act defined objects objects graph (action.preserves graph member)
  refine ⟨function, ?_, ?_⟩
  · intro first second target one two
    obtain ⟨firstIn, firstEq⟩ := (parameterGraph_apply ..).mp one
    obtain ⟨secondIn, secondEq⟩ := (parameterGraph_apply ..).mp two
    have same := congrArg (act (reverseGraph graph)) (firstEq.symm.trans secondEq)
    simpa only [action.reverse_apply group member firstIn, action.reverse_apply group member secondIn] using same
  · apply mem_ext_iff.mpr
    intro target
    constructor
    · intro inside
      obtain ⟨source, edge⟩ := mem_range_iff.mp inside
      exact (mem_of_mem_functions function edge).2
    · intro inside
      exact mem_range_iff.mpr ⟨act (reverseGraph graph) target,
        (parameterGraph_apply ..).mpr ⟨action.preserves _ (group.reverse_mem graph member) target inside,
          (action.apply_reverse group member inside).symm⟩⟩

theorem GroupAction.graph_identity {carrier family objects : V} {act : V → V → V}
    (action : GroupAction carrier family (fun object => object ∈ objects) act)
    (group : PermutationFamily carrier family) (defined : ℒₛₑₜ-function₂[V] act) :
    parameterGraph act defined objects (SetTheory.identity carrier) = SetTheory.identity objects := by
  apply function_ext (action.permutationGraph group defined group.identity_mem).function (identity_mem_function objects)
  intro source inside target _ edge
  have reads := (parameterGraph_apply ..).mp edge
  exact kpair_mem_identity_iff.mpr ⟨inside, (reads.2.trans (action.identity source inside)).symm⟩

theorem GroupAction.graph_compose {carrier family objects : V} {act : V → V → V}
    (action : GroupAction carrier family (fun object => object ∈ objects) act)
    (group : PermutationFamily carrier family) (defined : ℒₛₑₜ-function₂[V] act)
    {first second : V} (firstIn : first ∈ family) (secondIn : second ∈ family) :
    parameterGraph act defined objects (SetTheory.compose first second) =
      SetTheory.compose (parameterGraph act defined objects first) (parameterGraph act defined objects second) := by
  apply function_ext (action.permutationGraph group defined (group.compose_mem first firstIn second secondIn)).function
    ((action.permutationGraph group defined firstIn).compose (action.permutationGraph group defined secondIn)).function
  intro source inside target _ edge
  have reads := (parameterGraph_apply ..).mp edge
  exact kpair_mem_compose_iff.mpr ⟨act first source,
    (parameterGraph_apply ..).mpr ⟨inside, rfl⟩,
    (parameterGraph_apply ..).mpr ⟨action.preserves first firstIn source inside,
      reads.2.trans (action.compose first firstIn second secondIn source inside)⟩⟩

theorem GroupAction.graph_reverse {carrier family objects : V} {act : V → V → V}
    (action : GroupAction carrier family (fun object => object ∈ objects) act)
    (group : PermutationFamily carrier family) (defined : ℒₛₑₜ-function₂[V] act)
    {graph : V} (member : graph ∈ family) :
    parameterGraph act defined objects (reverseGraph graph) =
      reverseGraph (parameterGraph act defined objects graph) := by
  apply (action.permutationGraph group defined member).inverse_of_compose
    (action.permutationGraph group defined (group.reverse_mem graph member))
  rw [← action.graph_compose group defined member (group.reverse_mem graph member),
    (group.permutation graph member).compose_reverse, action.graph_identity group defined]

end OpenTuring.SetTheory.Actions
