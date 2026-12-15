module
public import OpenTuring.SetTheory.Classes.ConstructibleRangeBounds
public import OpenTuring.SetTheory.Classes.ConstructibleUniverse
public import OpenTuring.SetTheory.Order.ClosedPools

/-! Actual closed constructible pools.  Hereditary-size condensation
supplies subset closure, regularity bounds represented ranges, and the
proved first-appearance order bounds every predecessor segment. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem constructible_successor_segment_closed (hierarchy : EnumeratedHierarchy V)
    (stages : ∀ a : Ordinal V, hierarchy.stage a = relativeConstructibleStage (∅ : V) a)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {k x : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k)
    (inside : x ∈ relativeConstructibleStage (∅ : V) (successorCardinal k)) :
    hierarchy.predecessors x ∈ relativeConstructibleStage (∅ : V) (successorCardinal k) := by
  obtain ⟨a, aIn, appears⟩ := (mem_stage_limit (∅ : V)
    (successorCardinal_ordinal k).toOrdinal (successorCardinal_nonzero infinite)
    (successorCardinal_limit infinite) x).mp inside
  have aOrdinal := (successorCardinal_ordinal k).of_mem aIn
  have stageEquation := stages aOrdinal.toOrdinal
  change hierarchy.stage a = relativeConstructibleStage (∅ : V) a at stageEquation
  have level : x ∈ hierarchy.stage a := stageEquation.symm ▸ appears
  have least : (hierarchy.appearance_ordinal x).toOrdinal ≤ aOrdinal.toOrdinal :=
    (hierarchy.appearance_spec x).2.2 a aOrdinal level
  have appearanceIn : hierarchy.appearance x ∈ successorCardinal k :=
    show (hierarchy.appearance_ordinal x).toOrdinal < (successorCardinal_ordinal k).toOrdinal from
      lt_of_le_of_lt least (show aOrdinal.toOrdinal <
        (successorCardinal_ordinal k).toOrdinal from aIn)
  have included : hierarchy.predecessors x ⊆ relativeConstructibleStage (∅ : V)
      (hierarchy.appearance x) := by
    intro y member
    have inStage := hierarchy.globalOrder_bounded ((hierarchy.predecessors_spec y x).mp member)
    have firstStage := stages (hierarchy.appearance_ordinal x).toOrdinal
    change hierarchy.stage (hierarchy.appearance x) =
      relativeConstructibleStage (∅ : V) (hierarchy.appearance x) at firstStage
    exact firstStage ▸ inStage
  exact constructible_successor_subset_closed hierarchy.globalWellOrder constructible ordinal infinite
    (constructible_stage_in_successor infinite appearanceIn) included

theorem constructible_successor_closed (hierarchy : EnumeratedHierarchy V)
    (stages : ∀ a : Ordinal V, hierarchy.stage a = relativeConstructibleStage (∅ : V) a)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) {k : V}
    (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) :
    ClosedPool hierarchy.globalWellOrder
      (relativeConstructibleStage (∅ : V) (successorCardinal k)) where
  transitive := stages_transitive (∅ : V) (successorCardinal_ordinal k).toOrdinal
  omega := ordinals_in_stage (∅ : V) (successorCardinal_ordinal k).toOrdinal ω
    (omega_mem_successorCardinal infinite)
  subsets := fun _ member _ included => constructible_successor_subset_closed
    hierarchy.globalWellOrder constructible ordinal infinite member included
  ranges := fun _ member _ function => constructible_successor_range_bound
    hierarchy.globalWellOrder constructible ordinal infinite member function
  segments := fun _ member => constructible_successor_segment_closed hierarchy stages constructible
    ordinal infinite member

section InternalHost

local notation "Point" => ConstructiblePoint (∅ : V)
local instance constructibleClosedZF : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

/-- Every infinite ordinal bound in the actual constructible host yields
a closed pool, with no closedness assumption on the ambient ZF model. -/
theorem constructible_closed_pool {k : Point} (ordinal : IsOrdinal k) (infinite : (ω : Point) ⊆ k) :
    ClosedPool (constructibleGlobalWellOrder (V := V))
      (relativeConstructibleStage (∅ : Point) (successorCardinal k)) :=
  constructible_successor_closed constructibleHierarchy constructibleHierarchy_stage
    constructible_universe ordinal infinite

end InternalHost
end OpenTuring.SetTheory.Classes
