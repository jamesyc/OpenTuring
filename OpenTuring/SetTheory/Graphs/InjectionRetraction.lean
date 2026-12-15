module
public import OpenTuring.SetTheory.Graphs.CardinalOperations

/-! A represented injection of a nonempty set supplies a represented
surjection in the reverse direction, with a fixed default off its range. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem surjection_of_cardLE {A B : V} (populated : IsNonempty A) (injection : A ≤# B) :
    ∃ graph ∈ A ^ B, range graph = A := by
  classical
  obtain ⟨point, pointIn⟩ := populated.nonempty
  obtain ⟨f, function, unique⟩ := injection
  let R (y x : V) := (x ∈ A ∧ (⟨x, y⟩ₖ : V) ∈ f) ∨
    ((¬∃ z ∈ A, (⟨z, y⟩ₖ : V) ∈ f) ∧ x = point)
  have defined : ℒₛₑₜ-relation[V] R := by unfold R; definability
  have total (y : V) (_ : y ∈ B) : ∃! x, R y x := by
    by_cases covered : ∃ x ∈ A, (⟨x, y⟩ₖ : V) ∈ f
    · obtain ⟨x, xIn, hit⟩ := covered
      refine ⟨x, .inl ⟨xIn, hit⟩, ?_⟩
      intro z read
      rcases read with ⟨_, other⟩ | ⟨none, _⟩
      · exact unique z x y other hit
      · exact (none ⟨x, xIn, hit⟩).elim
    · exact ⟨point, .inr ⟨covered, rfl⟩, fun x read =>
        read.elim (fun hit => (covered ⟨x, hit⟩).elim) And.right⟩
  obtain ⟨graph, fn, reads⟩ := relation_graph_exists B A R defined total
    (fun _ _ x read => read.elim And.left (fun h => h.2.symm ▸ pointIn))
  refine ⟨graph, fn, mem_ext_iff.mpr fun x => ?_⟩
  constructor
  · exact fun hx => range_subset_of_mem_function fn x hx
  · intro xIn
    obtain ⟨y, yIn, hit⟩ := exists_of_mem_function function x xIn
    exact mem_range_of_kpair_mem ((reads y yIn x).mpr (.inl ⟨xIn, hit⟩))

end OpenTuring.SetTheory.Graphs
