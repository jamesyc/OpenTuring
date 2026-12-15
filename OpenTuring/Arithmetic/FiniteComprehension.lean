module
public import OpenTuring.Arithmetic.FullInduction
public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-! Bounded truth tables for arbitrary fixed arithmetic predicates in PA.
The table is one internal finite-set code, and its bound may be nonstandard.
Only the predicate's actual first-order definability is required. -/
@[expose] public section
namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem bounded_comprehension {predicate : V → Prop}
    (defined : ℒₒᵣ-predicate predicate) (bound : V) :
    ∃ table : V, ∀ x, x ∈ table ↔ x < bound ∧ predicate x := by
  apply induction (P := fun n : V => ∃ table : V, ∀ x, x ∈ table ↔ x < n ∧ predicate x)
  · let := defined
    definability
  · exact ⟨∅,by simp⟩
  · intro n ih
    obtain ⟨table,correct⟩ := ih
    by_cases last : predicate n
    · refine ⟨insert n table,?_⟩
      intro x
      rw [mem_bitInsert_iff,correct]
      constructor
      · rintro (rfl | ⟨small,valid⟩)
        · exact ⟨lt_add_one _,last⟩
        · exact ⟨lt_trans small (lt_add_one n),valid⟩
      · rintro ⟨small,valid⟩
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr small) with before | rfl
        · exact .inr ⟨before,valid⟩
        · exact .inl rfl
    · refine ⟨table,?_⟩
      intro x
      rw [correct]
      constructor
      · rintro ⟨small,valid⟩
        exact ⟨lt_trans small (lt_add_one n),valid⟩
      · rintro ⟨small,valid⟩
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr small) with before | rfl
        · exact ⟨before,valid⟩
        · exact (last valid).elim

theorem finite_comprehension {predicate : V → Prop}
    (defined : ℒₒᵣ-predicate predicate) (source : V) :
    ∃ table : V, ∀ x, x ∈ table ↔ x ∈ source ∧ predicate x := by
  have guarded : ℒₒᵣ-predicate (fun x => x ∈ source ∧ predicate x) := by
    let := defined
    definability
  obtain ⟨table,correct⟩ := bounded_comprehension guarded source
  refine ⟨table,fun x => ?_⟩
  rw [correct]
  exact ⟨fun h => h.2,fun h => ⟨lt_of_mem h.1,h⟩⟩

end OpenTuring.ArithmeticModel
