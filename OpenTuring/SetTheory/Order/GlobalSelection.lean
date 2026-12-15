module
public import OpenTuring.SetTheory.Order.GlobalWellOrder

/-! Uniform first-order selection in a definable global well-order.
The value is the least witness when witnesses exist, and otherwise empty. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order.DefinableGlobalWellOrder

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

def Selection (R : V → V → Prop) (x y : V) : Prop :=
  (R x y ∧ ∀ z, R x z → y = z ∨ order.relation y z) ∨
    ((¬∃ z, R x z) ∧ y = ∅)

theorem selection_defined {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-relation[V] (order.Selection R) := by
  let orderDef := order.defined
  unfold Selection
  definability

theorem selection_existsUnique {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) (x : V) :
    ∃! y, order.Selection R x y := by
  classical
  by_cases populated : ∃ y, R x y
  · obtain ⟨y, holds, least⟩ := order.least (R x) (by definability) populated
    refine ⟨y, .inl ⟨holds, least⟩, ?_⟩
    intro z selected
    rcases selected with ⟨zHolds, zLeast⟩ | ⟨none, _⟩
    · rcases zLeast y holds with same | before
      · exact same
      · rcases least z zHolds with same | reverse
        · exact same.symm
        · exact (order.asymmetric before reverse).elim
    · exact (none populated).elim
  · exact ⟨∅, .inr ⟨populated, rfl⟩, fun y selected =>
      selected.elim (fun h => (populated ⟨y, h.1⟩).elim) And.right⟩

noncomputable def select (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) (x : V) : V :=
  Classical.choose! (order.selection_existsUnique defined x)

theorem select_selection {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) (x : V) :
    order.Selection R x (order.select R defined x) :=
  Classical.choose!_spec (order.selection_existsUnique defined x)

theorem select_defined {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-function₁[V] (order.select R defined) := by
  have graph := (order.selection_defined defined).retraction (![1, 0] : Fin 2 → Fin 2)
  exact graph.of_iff fun v =>
    Classical.choose!_eq_iff_right (order.selection_existsUnique defined (v 1))

theorem select_spec {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R) (x : V)
    (existsWitness : ∃ y, R x y) : R x (order.select R defined x) := by
  rcases order.select_selection defined x with found | missing
  · exact found.1
  · exact (missing.1 existsWitness).elim

theorem select_least {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    {x y : V} (witness : R x y) :
    order.select R defined x = y ∨ order.relation (order.select R defined x) y := by
  rcases order.select_selection defined x with found | missing
  · exact found.2 y witness
  · exact (missing.1 ⟨y,witness⟩).elim

end OpenTuring.SetTheory.Order.DefinableGlobalWellOrder
