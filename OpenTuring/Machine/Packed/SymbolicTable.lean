module

public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Binary.Transition
public import OpenTuring.Machine.Binary.StateEncoding


/-! A finite symbolic table for a literal packed machine, preserving its
numeric state labels. -/

@[expose] public section

namespace OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- Destinations in packed row order, before removing duplicates. -/
def rowTargetCodes (m : Machine format) : List Nat :=
  (List.finRange m.workingStates).flatMap fun q =>
    [false, true].map fun read => (RowFormat.decode (m.rowCode q read)).next

/-- Enumerate the starting state, every working state, and the actual row
destinations. A wide format does not require enumerating unused labels. -/
def stateCodes (m : Machine format) (start : Nat) : List Nat :=
  (start :: List.range m.workingStates ++ rowTargetCodes m).eraseDups

abbrev StateLabel (m : Machine format) (start : Nat) := {q : Nat // q ∈ stateCodes m start}

theorem start_mem_stateCodes (m : Machine format) (start : Nat) :
    start ∈ stateCodes m start := by
  simp [stateCodes]

theorem working_mem_stateCodes (m : Machine format) {start q : Nat} (active : q < m.workingStates) :
    q ∈ stateCodes m start := by
  simp [stateCodes, active]

theorem row_target_mem_stateCodes (m : Machine format) {start q : Nat} {read : Bool} {row : Row}
    (found : m.row? q read = some row) : row.next ∈ stateCodes m start := by
  unfold Machine.row? at found
  split at found
  next active =>
    cases found
    have bit : read ∈ [false, true] := by cases read <;> decide
    have target : (RowFormat.decode (m.rowCode ⟨q, active⟩ read)).next ∈ rowTargetCodes m :=
      List.mem_flatMap.mpr ⟨⟨q, active⟩, List.mem_finRange _, List.mem_map.mpr ⟨read, bit, rfl⟩⟩
    simp [stateCodes, target]
  next => contradiction

def stateEncoding (m : Machine format) (start : Nat) : Binary.StateEncoding (StateLabel m start) :=
  ⟨(stateCodes m start).attach, List.mem_attach _, Subtype.val, fun _ _ h => Subtype.ext h⟩

def startLabel (m : Machine format) (start : Nat) : StateLabel m start :=
  ⟨start, start_mem_stateCodes m start⟩

/-- An out-of-range label has no outgoing transitions on either bit. -/
def symbolicTable (m : Machine format) (start : Nat) : Binary.Transition (StateLabel m start) :=
  fun q read =>
    match found : m.row? q.val read with
    | none => none
    | some row =>
      some ⟨row.write, if row.right then .right else .left,
        ⟨row.next, row_target_mem_stateCodes m found⟩⟩

/-- Undefined symbolic entries are exactly the nonworking numeric labels. -/
theorem symbolicTable_none_iff (m : Machine format) (start : Nat)
    (q : StateLabel m start) (read : Bool) :
    symbolicTable m start q read = none ↔ ¬q.val < m.workingStates := by
  unfold symbolicTable
  split
  next absent =>
    have limit : ¬q.val < m.workingStates := by
      intro active
      unfold Machine.row? at absent
      rw [dite_eq_left active] at absent
      contradiction
    exact ⟨fun _ => limit,fun _ => rfl⟩
  next row present =>
    constructor
    · intro bad
      cases bad
    · intro inactive
      unfold Machine.row? at present
      rw [dite_eq_right inactive] at present
      contradiction

end OpenTuring.Machine.Packed
