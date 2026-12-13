module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
public import Foundation.FirstOrder.SetTheory.Z.Z
public import Foundation.FirstOrder.SetTheory.Ordinal

@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

noncomputable def boundedRelationGraph (A B : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) : V :=
  sep (A ×ˢ B) (fun p => ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y) (by definability)

theorem mem_boundedRelationGraph {A B p : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    p ∈ boundedRelationGraph A B R defined ↔ p ∈ A ×ˢ B ∧ ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y := mem_sep_iff

theorem boundedRelationGraph_reads {A B x y : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    (⟨x, y⟩ₖ : V) ∈ boundedRelationGraph A B R defined ↔ x ∈ A ∧ y ∈ B ∧ R x y := by
  simp [mem_boundedRelationGraph, kpair_iff, and_assoc]

/-- The bounded relation graph is a function exactly when each input has
one admissible output in the displayed codomain. -/
theorem boundedRelationGraph_function {A B : V} {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R)
    (each : ∀ x ∈ A, ∃! y, y ∈ B ∧ R x y) :
    boundedRelationGraph A B R defined ∈ B ^ A := by
  apply mem_function.intro
  · exact fun _ h => (mem_boundedRelationGraph.mp h).1
  · intro x inside
    simpa only [boundedRelationGraph_reads, inside, true_and] using each x inside

/-- Domain-local totality and uniqueness suffice to construct a definable
graph when all its outputs are in the given bound. -/
theorem relation_graph_exists (A B : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (total : ∀ x ∈ A, ∃! y, R x y) (bounded : ∀ x ∈ A, ∀ y, R x y → y ∈ B) :
    ∃ g ∈ B ^ A, ∀ x ∈ A, ∀ y, (⟨x, y⟩ₖ : V) ∈ g ↔ R x y := by
  refine ⟨boundedRelationGraph A B R defined, boundedRelationGraph_function defined ?_, ?_⟩
  · intro x inside
    obtain ⟨y, relation, unique⟩ := total x inside
    exact ⟨y, ⟨bounded x inside y relation, relation⟩, fun z h => unique z h.2⟩
  · intro x inside y
    exact boundedRelationGraph_reads.trans
      ⟨fun found => found.2.2, fun found => ⟨inside, bounded x inside y found, found⟩⟩

theorem pair_components_in {d x y : V} (tr : IsTransitive d) (mem : ⟨x,y⟩ₖ ∈ d) :
    x ∈ d ∧ y ∈ d := by
  have inside : ({x,y} : V) ∈ d := tr.transitive _ mem _ (by simp [kpair])
  exact ⟨tr.transitive _ inside _ (by simp),tr.transitive _ inside _ (by simp)⟩

end OpenTuring.SetTheory.Graphs
