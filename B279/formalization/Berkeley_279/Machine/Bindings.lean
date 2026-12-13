module
public import Berkeley_279.Machine.Literal
@[expose] public section

namespace Berkeley_279.Machine

open OpenTuring.Machine.Packed

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- Every row of the literal array is present in the packed machine; all targets
are working labels or the single designated halt label. -/
theorem literal_binding :
    machine.workingStates = 279 ∧ literal.size = 558 ∧
    (literal.toList.zipIdx.all fun (row, i) => machine.table.lookup i == row) = true ∧
    (literal.toList.all fun row => row / 4 ≤ 279) = true ∧
    (literal.toList.zipIdx.filter fun (row, _) => row / 4 == 279) = [(1117, 314)] := by
  decide +kernel

theorem working_states : machine.workingStates = 279 := rfl

/-- There are precisely two source actions per working state. -/
theorem transition_count : literal.size = 2 * machine.workingStates := by
  decide +kernel

/-- The designated terminal label has no outgoing transition on any tape. -/
theorem terminal_stops (left right : Nat) :
    step machine ⟨279, left, right⟩ = none := by
  simp only [step, working_states, Nat.le_refl, ↓reduceIte]

end Berkeley_279.Machine
