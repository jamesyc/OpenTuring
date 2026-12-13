module
public import OpenTuring.SetTheory.Graphs.SelfCode
public import OpenTuring.SetTheory.Graphs.IncidenceMap

/-! The exact source sentence moves a point by a set-coded injective map
preserving any specified definable relation of positive finite arity. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem graphSentence_has_relational_movement
    (sentence : GraphSentenceMeaning (fun x y : V => x ∈ y)) :
    ∃ a : V, ∀ N : V, IsTransitive N → a ⊆ N →
      ∀ (n : Nat) (P : V → Prop), (ℒₛₑₜ-predicate P) →
        ∃ j : V, RelationalSelfMap N (n + 1) P j ∧ ∃ z ∈ a, ⟨z,z⟩ₖ ∉ j := by
  obtain ⟨a, movement⟩ := SelfCode.graphSentence_has_setMultimap sentence
  refine ⟨a, fun N transitive inside n P pDef => ?_⟩
  obtain ⟨h, anchor⟩ := IncidenceSet.exists_anchor (arity := n + 1) pDef transitive
  let G := IncidenceSet.carrier (arity := n + 1) N h P pDef
  let edges := IncidenceSet.edges (arity := n + 1) N h P pDef
  have originals (x : V) (hx : x ∈ N) : x ∈ G :=
    (IncidenceSet.mem_carrier N h P pDef x).mpr ⟨.point x, hx, rfl⟩
  obtain ⟨H, map, z, inA, missing⟩ := movement G edges
    (fun x hx => originals x (inside x hx)) (IncidenceSet.edges_subset N h P pDef)
    (fun _ hx => IncidenceSet.edges_outgoing pDef transitive hx)
  obtain ⟨j, embedding, trace⟩ := IncidenceSet.relational_map pDef transitive anchor map
  exact ⟨j, embedding, z, inA, fun diagonal => missing ((trace z z).mp diagonal).2.2⟩

end OpenTuring.SetTheory.Graph
