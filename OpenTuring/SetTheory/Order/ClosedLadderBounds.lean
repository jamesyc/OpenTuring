module
public import OpenTuring.SetTheory.Order.ClosedLadders

/-! Monotonicity and index bounds of the actual closed-pool ladder. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.ClosedLadder
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order)

theorem index_self (index : Ordinal V) : (index : V) ∈ ladder.level index :=
  (ladder.closed index).transitive.transitive _ (ladder.index index) _ (mem_succ_self _)

theorem level_subset {before after : Ordinal V} (included : before ≤ after) :
    ladder.level before ⊆ ladder.level after := by
  rcases lt_or_eq_of_le included with strict | same
  · exact (ladder.closed after).transitive.transitive _ (ladder.previous after before strict)
  · exact same ▸ subset_refl _

theorem level_in_next {before after : Ordinal V} (included : before ≤ after) :
    ladder.level before ∈ ladder.level after.succ :=
  ladder.previous after.succ before (lt_of_le_of_lt included (Ordinal.lt_succ after))

theorem next_level_subset {before after : Ordinal V} (strict : before < after) :
    ladder.level before.succ ⊆ ladder.level after :=
  ladder.level_subset (Ordinal.subset_succ_iff.mpr strict)

theorem next_level_in_next {before after : Ordinal V} (strict : before < after) :
    ladder.level before.succ ∈ ladder.level after.succ :=
  ladder.level_in_next (Ordinal.subset_succ_iff.mpr strict)

end OpenTuring.SetTheory.Order.ClosedLadder
