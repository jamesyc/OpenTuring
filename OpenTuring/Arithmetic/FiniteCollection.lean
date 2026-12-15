module
public import OpenTuring.Arithmetic.FullInduction
public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-! A finite collection bound inside arbitrary PA models. The relation must
have an actual arithmetic definition, and the interval or finite set may
have nonstandard size. No external finiteness assumption is used. -/
@[expose] public section
namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem interval_witness_bound {relation : V → V → Prop}
    (defined : ℒₒᵣ-relation relation) (limit : V)
    (total : ∀ x < limit, ∃ y, relation x y) :
    ∃ bound, ∀ x < limit, ∃ y < bound, relation x y := by
  have allLimits : ∀ n : V, (∀ x < n, ∃ y, relation x y) →
      ∃ bound, ∀ x < n, ∃ y < bound, relation x y := by
    apply induction
    · let := defined
      definability
    · intro _
      exact ⟨0,by simp⟩
    · intro n ih witnesses
      obtain ⟨bound,earlier⟩ := ih (fun x within => witnesses x
        (lt_trans within (lt_add_one n)))
      obtain ⟨last,lastValid⟩ := witnesses n (lt_add_one n)
      refine ⟨bound + last + 1,?_⟩
      intro x within
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr within) with before | rfl
      · obtain ⟨y,small,valid⟩ := earlier x before
        exact ⟨y,lt_of_lt_of_le small (by simp),valid⟩
      · exact ⟨last,lt_of_le_of_lt (by simp) (lt_add_one (bound+last)),lastValid⟩
  exact allLimits limit total

theorem finite_witness_bound {relation : V → V → Prop}
    (defined : ℒₒᵣ-relation relation) (source : V)
    (total : ∀ x ∈ source, ∃ y, relation x y) :
    ∃ bound, ∀ x ∈ source, ∃ y < bound, relation x y := by
  classical
  have guarded : ℒₒᵣ-relation (fun x y => x ∈ source → relation x y) := by
    let := defined
    definability
  obtain ⟨bound,uniform⟩ := interval_witness_bound guarded source (by
    intro x _
    by_cases member : x ∈ source
    · obtain ⟨y,valid⟩ := total x member
      exact ⟨y,fun _ => valid⟩
    · exact ⟨0,fun h => (member h).elim⟩)
  exact ⟨bound,fun x member => by
    obtain ⟨y,small,valid⟩ := uniform x (lt_of_mem member)
    exact ⟨y,small,valid member⟩⟩

end OpenTuring.ArithmeticModel
