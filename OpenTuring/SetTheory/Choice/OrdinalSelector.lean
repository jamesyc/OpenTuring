module
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! Uniform definable selection of least ordinal witnesses in a model of Zermelo set theory. -/
public section
namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Select the least ordinal satisfying the predicate at each input.
When there is no witness, the selector returns zero. -/
theorem definable_ordinal_selector (P : V → V → Prop) (defined : ℒₛₑₜ-relation[V] P) :
    ∃ f : V → V, (ℒₛₑₜ-function₁[V] f) ∧
      ∀ t, (IsOrdinal (f t) ∧ P t (f t) ∧ ∀ z, IsOrdinal z → P t z → f t ⊆ z) ∨
        ((¬∃ z, IsOrdinal z ∧ P t z) ∧ f t = ∅) := by
  let least (t y : V) := IsOrdinal y ∧ P t y ∧ ∀ z, IsOrdinal z → P t z → y ⊆ z
  let selected (t y : V) := least t y ∨ ((¬∃ z, IsOrdinal z ∧ P t z) ∧ y = ∅)
  have selection (t : V) : ∃! y, selected t y := by
    by_cases haveWitness : ∃ y, IsOrdinal y ∧ P t y
    · have predicate : ℒₛₑₜ-predicate (P t) := by definability
      have present := haveWitness
      obtain ⟨y, ord, proof⟩ := present
      obtain ⟨a, holds, minimal⟩ := exists_minimal (P t) predicate ⟨ord.toOrdinal, proof⟩
      have atA : least t (a : V) := ⟨a.ordinal, holds, fun z zOrd atZ => minimal zOrd.toOrdinal atZ⟩
      refine ⟨a, .inl atA, fun b hit => ?_⟩
      have chosen := hit.resolve_right fun h => h.1 haveWitness
      exact subset_antisymm (chosen.2.2 a a.ordinal holds) (minimal chosen.1.toOrdinal chosen.2.1)
    · refine ⟨∅, .inr ⟨haveWitness, rfl⟩, fun y h => ?_⟩
      exact (h.resolve_left fun least => haveWitness ⟨y, least.1, least.2.1⟩).2
  let F (t : V) := Classical.choose! (selection t)
  have reads (t y : V) : y = F t ↔ selected t y := Classical.choose!_eq_iff_right (selection t)
  have graph : ℒₛₑₜ-function₁ F := by
    have ordinal := (IsOrdinal.defined (V := V)).to_definable
    have candidate : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => IsOrdinal (e 1) ∧ P (e 0) (e 1)) :=
      (ordinal.retraction (![1] : Fin 1 → Fin 2)).and defined
    have compare : (ℒₛₑₜ).Definable (fun e : Fin 3 → V => e 1 ⊆ e 0) := by definability
    have leastDef : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => least (e 1) (e 0)) :=
      ((candidate.retraction ![1, 0]).and
        (Definable.all (R := fun e z => IsOrdinal z → P (e 1) z → e 0 ⊆ z)
          ((ordinal.retraction ![0]).imp ((defined.retraction ![2, 0]).imp compare)))).of_iff
        fun _ => and_assoc.symm
    have present : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => ∃ z, IsOrdinal z ∧ P (e 1) z) :=
      Definable.exs (R := fun e z => IsOrdinal z ∧ P (e 1) z) (candidate.retraction ![2, 0])
    have empty : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 0 = ∅) := by definability
    have spec : ℒₛₑₜ-relation (fun y t => selected t y) := leastDef.or (present.not.and empty)
    exact spec.of_iff fun v => reads (v 1) (v 0)
  exact ⟨F, graph, fun t => (reads t (F t)).mp rfl⟩

end OpenTuring.SetTheory.Choice
