module
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Uniform least-ordinal selection for a definable family of inhabited
ordinal classes.  This does not invoke Choice in the object model. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FirstOrdinal (R : V → V → Prop) (x a : V) : Prop :=
  IsOrdinal a ∧ R x a ∧ ∀ b, IsOrdinal b → R x b → a ⊆ b

theorem firstOrdinal_defined {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-relation[V] (FirstOrdinal R) := by
  unfold FirstOrdinal
  definability

theorem firstOrdinal_existsUnique {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R) (x : V)
    (inhabited : ∃ a : Ordinal V, R x a) : ∃! a, FirstOrdinal R x a := by
  have predicate : ℒₛₑₜ-predicate[V] (R x) := by definability
  obtain ⟨a, holds, least⟩ := exists_minimal (R x) predicate inhabited
  refine ⟨a, ⟨a.ordinal, holds, fun b hb h => least hb.toOrdinal h⟩, ?_⟩
  intro b chosen
  exact subset_antisymm (chosen.2.2 a a.ordinal holds) (least chosen.1.toOrdinal chosen.2.1)

noncomputable def leastOrdinalFunction (R : V → V → Prop)
    (defined : ℒₛₑₜ-relation[V] R)
    (inhabited : ∀ x, ∃ a : Ordinal V, R x a) (x : V) : V :=
  Classical.choose! (firstOrdinal_existsUnique defined x (inhabited x))

theorem leastOrdinalFunction_spec {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R)
    (inhabited : ∀ x, ∃ a : Ordinal V, R x a) (x : V) :
    FirstOrdinal R x (leastOrdinalFunction R defined inhabited x) :=
  Classical.choose!_spec (firstOrdinal_existsUnique defined x (inhabited x))

theorem leastOrdinalFunction_defined {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R)
    (inhabited : ∀ x, ∃ a : Ordinal V, R x a) :
    ℒₛₑₜ-function₁[V] (leastOrdinalFunction R defined inhabited) := by
  have graph := (firstOrdinal_defined defined).retraction (![1, 0] : Fin 2 → Fin 2)
  exact graph.of_iff fun v =>
    Classical.choose!_eq_iff_right (firstOrdinal_existsUnique defined (v 1) (inhabited (v 1)))

end OpenTuring.SetTheory.Order
