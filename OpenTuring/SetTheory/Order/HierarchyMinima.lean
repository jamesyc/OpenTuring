module
public import OpenTuring.SetTheory.Order.HierarchyOrder

/-! Class minima and set-sized predecessor segments of the order
constructed from an enumerated hierarchy. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice.EnumeratedHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (h : EnumeratedHierarchy V)

/-- Every nonempty internally definable class has a least member.
There is no assertion about arbitrary external subsets of the model. -/
theorem globalOrder_least (P : V → Prop) (defined : ℒₛₑₜ-predicate[V] P)
    (inhabited : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ h.GlobalOrder x y := by
  let firstDef := h.appearance_defined
  let positionDef := h.position_defined
  let A (a : V) := ∃ x, P x ∧ h.appearance x = a
  have aDef : ℒₛₑₜ-predicate[V] A := by unfold A; definability
  obtain ⟨seed, seedP⟩ := inhabited
  obtain ⟨a, ⟨x, xP, firstX⟩, leastA⟩ := exists_minimal A aDef
    ⟨(h.appearance_ordinal seed).toOrdinal, seed, seedP, rfl⟩
  let B (i : V) := ∃ x, P x ∧ h.appearance x = (a : V) ∧ h.position x = i
  have bDef : ℒₛₑₜ-predicate[V] B := by unfold B; definability
  obtain ⟨b, ⟨y, yP, firstY, positionY⟩, leastB⟩ := exists_minimal B bDef
    ⟨(h.position_ordinal x).toOrdinal, x, xP, firstX, rfl⟩
  refine ⟨y, yP, fun z zP => ?_⟩
  rcases h.globalOrder_compare y z with before | same | after
  · exact .inr before
  · exact .inl same
  · rcases after with earlier | ⟨equal, lower⟩
    · have forbidden : h.appearance z ∈ (a : V) := firstY ▸ earlier
      exact (not_lt_of_ge (leastA (h.appearance_ordinal z).toOrdinal
        ⟨z, zP, rfl⟩) forbidden).elim
    · have forbidden : h.position z ∈ (b : V) := positionY ▸ lower
      exact (not_lt_of_ge (leastB (h.position_ordinal z).toOrdinal
        ⟨z, zP, equal.trans firstY, rfl⟩) forbidden).elim

theorem globalOrder_bounded {x y : V} (before : h.GlobalOrder x y) :
    x ∈ h.stage (h.appearance y) := by
  rcases before with earlier | ⟨same, _⟩
  · exact h.monotone (h.appearance_ordinal x).toOrdinal
      (h.appearance_ordinal y).toOrdinal (le_of_lt earlier) x (h.appearance_spec x).2.1
  · exact same ▸ (h.appearance_spec x).2.1

theorem before_defined (y : V) : ℒₛₑₜ-predicate[V] (fun x => h.GlobalOrder x y) := by
  let orderDef := h.globalOrder_defined
  definability

/-- A single ambient set contains every predecessor of a point. -/
noncomputable def predecessors (y : V) : V :=
  sep (h.stage (h.appearance y)) (fun x => h.GlobalOrder x y) (before_defined h y)

theorem predecessors_spec (x y : V) : x ∈ h.predecessors y ↔ h.GlobalOrder x y := by
  rw [predecessors, mem_sep_iff]
  exact ⟨And.right, fun before => ⟨h.globalOrder_bounded before, before⟩⟩

theorem predecessors_defined : ℒₛₑₜ-function₁[V] h.predecessors := by
  let orderDef := h.globalOrder_defined
  let R (out y : V) := ∀ x, x ∈ out ↔ h.GlobalOrder x y
  have graph : ℒₛₑₜ-relation[V] R := by unfold R; definability
  exact graph.of_iff fun v => by
    change v 0 = h.predecessors (v 1) ↔ ∀ x, x ∈ v 0 ↔ h.GlobalOrder x (v 1)
    rw [mem_ext_iff]
    constructor
    · exact fun reads x => (reads x).trans (h.predecessors_spec x (v 1))
    · exact fun reads x => (reads x).trans (h.predecessors_spec x (v 1)).symm

theorem globalOrder_wellFounded (A : V) : InternallyWellFounded A h.GlobalOrder := by
  intro S _ populated
  obtain ⟨x, inS, least⟩ := h.globalOrder_least (fun x => x ∈ S)
    (by definability) populated.nonempty
  refine ⟨x, inS, fun y hy earlier => ?_⟩
  rcases least y hy with same | before
  · exact h.globalOrder_irrefl x (same.symm ▸ earlier)
  · exact h.globalOrder_asymmetric before earlier

end OpenTuring.SetTheory.Choice.EnumeratedHierarchy
