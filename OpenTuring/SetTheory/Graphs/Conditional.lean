module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

/-! Definability of a function selected by an internally definable case. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

theorem conditional_definable {P : V → Prop} [DecidablePred P] {f g : V → V}
    (predicate : ℒₛₑₜ-predicate[V] P)
    (first : ℒₛₑₜ-function₁[V] f) (second : ℒₛₑₜ-function₁[V] g) :
    ℒₛₑₜ-function₁[V] (fun x => if P x then f x else g x) := by
  let R (y x : V) := (P x ∧ y = f x) ∨ (¬P x ∧ y = g x)
  have defined : ℒₛₑₜ-relation[V] R := by unfold R; definability
  exact defined.of_iff fun v => by by_cases h : P (v 1) <;> simp [R, h]

end OpenTuring.SetTheory.Graphs
