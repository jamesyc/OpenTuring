module
public import OpenTuring.SetTheory.Classes.ConstructibleClosedPools
public import OpenTuring.SetTheory.Order.ClosedLadders
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory

/-! A canonical closed-level ladder in the constructible host.  Two
Hartogs successors of the index/history bound give each new height.
The recursion is uniform in the final tower height. -/
@[expose] public section

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def ladderHistoryBound (history : V) : V :=
  ((ω : V) ∪ SetTheory.succ (lh history)) ∪ ⋃ˢ (range history)

theorem ladderHistoryBound_defined : ℒₛₑₜ-function₁[V] (ladderHistoryBound : V → V) := by
  unfold ladderHistoryBound
  definability

theorem ladderHistoryBound_infinite (history : V) : (ω : V) ⊆ ladderHistoryBound history :=
  fun _ member => mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl member)))

theorem ladderHistoryBound_index (history : V) : SetTheory.succ (lh history) ⊆ ladderHistoryBound history :=
  fun _ member => mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr member)))

theorem ladderHistoryBound_previous {history index : V} (sequence : Seq history)
    (inside : index ∈ lh history) : znth history index ⊆ ladderHistoryBound history := by
  intro x member
  exact mem_union_iff.mpr (.inr (mem_sUnion_iff.mpr
    ⟨znth history index, mem_range_iff.mpr ⟨index, sequence.znth inside⟩, member⟩))

noncomputable def ladderCardinalNext (history : V) : V :=
  successorCardinal (successorCardinal (ladderHistoryBound history))

theorem ladderCardinalNext_defined : ℒₛₑₜ-function₁[V] (ladderCardinalNext : V → V) := by
  let boundDef := ladderHistoryBound_defined (V := V)
  let successorDef := successorCardinal_defined (V := V)
  unfold ladderCardinalNext
  definability

noncomputable def ladderCardinal (index : V) : V :=
  transfiniteRec ladderCardinalNext ladderCardinalNext_defined index

theorem ladderCardinal_defined : ℒₛₑₜ-function₁[V] (ladderCardinal : V → V) :=
  transfiniteRec_definable ladderCardinalNext_defined

theorem ladderCardinal_history (a : Ordinal V) :
    ∃ history, Seq history ∧ lh history = (a : V) ∧
      (∀ b ∈ (a : V), znth history b = ladderCardinal b) ∧
      ladderCardinal (a : V) = successorCardinal (successorCardinal (ladderHistoryBound history)) :=
  transfiniteRec_history ladderCardinalNext ladderCardinalNext_defined a

theorem ladderCardinal_ordinal (a : Ordinal V) : IsOrdinal (ladderCardinal (a : V)) := by
  obtain ⟨history, _, _, _, computes⟩ := ladderCardinal_history a
  rw [computes]
  exact successorCardinal_ordinal _

theorem ladderCardinal_index (a : Ordinal V) : SetTheory.succ (a : V) ∈ ladderCardinal (a : V) := by
  obtain ⟨history, _, length, _, computes⟩ := ladderCardinal_history a
  have small : SetTheory.succ (a : V) ≤# ladderHistoryBound history :=
    cardLE_of_subset (length ▸ ladderHistoryBound_index history)
  have before : SetTheory.succ (a : V) ∈ successorCardinal (ladderHistoryBound history) :=
    ordinal_mem_successorCardinal a.succ.ordinal small
  rw [computes]
  exact (successorCardinal_ordinal _).transitive _
    (successorCardinal_above (successorCardinal_ordinal _)) _ before

theorem ladderCardinal_previous (a b : Ordinal V) (earlier : b < a) :
    ladderCardinal (b : V) ∈ ladderCardinal (a : V) := by
  obtain ⟨history, sequence, length, reads, computes⟩ := ladderCardinal_history a
  have earlierIn : (b : V) ∈ (a : V) := earlier
  have included := ladderHistoryBound_previous sequence (length.symm ▸ earlierIn)
  rw [reads (b : V) earlier] at included
  have before := ordinal_mem_successorCardinal (ladderCardinal_ordinal b) (cardLE_of_subset included)
  rw [computes]
  exact (successorCardinal_ordinal _).transitive _
    (successorCardinal_above (successorCardinal_ordinal _)) _ before

noncomputable def closedLadderLevel (index : V) : V :=
  relativeConstructibleStage (∅ : V) (ladderCardinal index)

theorem closedLadderLevel_defined : ℒₛₑₜ-function₁[V] (closedLadderLevel : V → V) := by
  let heightDef := ladderCardinal_defined (V := V)
  let stageDef := (relativeConstructibleStage_defines (V := V)).to_definable
  unfold closedLadderLevel
  definability

theorem closedLadderLevel_index (a : Ordinal V) : SetTheory.succ (a : V) ∈ closedLadderLevel (a : V) :=
  ordinals_in_stage (∅ : V) (ladderCardinal_ordinal a).toOrdinal _ (ladderCardinal_index a)

theorem closedLadderLevel_previous (a b : Ordinal V) (earlier : b < a) :
    closedLadderLevel (b : V) ∈ closedLadderLevel (a : V) := by
  obtain ⟨history, _, _, _, computes⟩ := ladderCardinal_history a
  have previous := ladderCardinal_previous a b earlier
  unfold closedLadderLevel
  rw [computes] at previous ⊢
  exact constructible_stage_in_successor
    ((successorCardinal_ordinal _).transitive ω
      (omega_mem_successorCardinal (ladderHistoryBound_infinite history))) previous

theorem closedLadderLevel_closed (hierarchy : EnumeratedHierarchy V)
    (stages : ∀ a : Ordinal V, hierarchy.stage a = relativeConstructibleStage (∅ : V) a)
    (constructible : ∀ x : V, RelativeConstructible ∅ x) (a : Ordinal V) :
    ClosedPool hierarchy.globalWellOrder (closedLadderLevel (a : V)) := by
  obtain ⟨history, _, _, _, computes⟩ := ladderCardinal_history a
  unfold closedLadderLevel
  rw [computes]
  exact constructible_successor_closed hierarchy stages constructible (successorCardinal_ordinal _)
    ((successorCardinal_ordinal _).transitive ω
      (omega_mem_successorCardinal (ladderHistoryBound_infinite history)))

section InternalHost

local notation "Point" => ConstructiblePoint (∅ : V)
local instance constructibleLadderZF : Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := class_zf (∅ : V)

/-- The actual constructible model carries a uniformly defined closed
ladder for all its internal ordinals, including nonstandard heights. -/
noncomputable def constructibleLadder : ClosedLadder (constructibleGlobalWellOrder (V := V)) where
  level := closedLadderLevel
  defined := closedLadderLevel_defined
  closed := closedLadderLevel_closed constructibleHierarchy constructibleHierarchy_stage constructible_universe
  index := closedLadderLevel_index
  previous := closedLadderLevel_previous

end InternalHost
end OpenTuring.SetTheory.Classes
