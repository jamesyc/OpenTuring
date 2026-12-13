module
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Binary.Transition
@[expose] public section

namespace OpenTuring.Machine.Packed

/-- Failure to represent a finite partial table in the packed row format. -/
inductive BinaryTableError where
  | workingBoundaryOutOfRange (working inputStates : Nat)
  | missingActiveRow (state : Nat) (read : Bool)
  | actionInTerminalState (state : Nat) (read : Bool)
  | targetOverflow (state : Nat) (read : Bool) (target capacity : Nat)
  deriving DecidableEq, Repr

def Row.ofBinaryAction {n : Nat} (a : Binary.Action (Fin n)) : Row :=
  ⟨a.next.val, a.write, match a.direction with | .right => true | .left => false⟩

-- The evaluator exposes these definitions for downstream kernel reduction.
namespace BinaryTable

def stateAt {n : Nat} (index : Fin (2 * n)) : Fin n :=
  ⟨index.val / 2, by have := index.isLt; omega⟩

def bitAt {n : Nat} (index : Fin (2 * n)) : Bool :=
  decide (index.val % 2 = 1)

private def cellIndex {n : Nat} (q : Fin n) (read : Bool) : Fin (2 * n) :=
  ⟨2 * q.val + read.toNat, by have := q.isLt; cases read <;> simp; omega⟩

@[simp] private theorem stateAt_cellIndex {n : Nat} (q : Fin n) (read : Bool) :
    stateAt (cellIndex q read) = q := by
  apply Fin.ext
  cases read <;> simp [stateAt, cellIndex]; omega

@[simp] private theorem bitAt_cellIndex {n : Nat} (q : Fin n) (read : Bool) :
    bitAt (cellIndex q read) = read := by
  cases read <;> simp [bitAt, cellIndex]

def cellError {n : Nat} (format : RowFormat) (working : Nat)
    (table : Binary.Transition (Fin n)) (q : Fin n) (read : Bool) : Option BinaryTableError :=
  match table q read with
  | none =>
    if q.val < working then some (.missingActiveRow q.val read) else none
  | some action =>
    if q.val < working then
      if action.next.val < format.capacity then none
      else some (.targetOverflow q.val read action.next.val format.capacity)
    else some (.actionInTerminalState q.val read)

def firstCellError {n : Nat} (format : RowFormat) (working : Nat)
    (table : Binary.Transition (Fin n)) : Option BinaryTableError :=
  (List.finRange (2 * n)).findSome? fun i => cellError format working table (stateAt i) (bitAt i)

theorem validCell {n : Nat} {format : RowFormat} {working : Nat}
    {table : Binary.Transition (Fin n)} (ok : firstCellError format working table = none)
    (q : Fin n) (read : Bool) : cellError format working table q read = none := by
  have found := List.findSome?_eq_none_iff.mp ok (cellIndex q read) (List.mem_finRange _)
  simpa using found

def digit {n : Nat} (format : RowFormat) (working : Nat) (bound : working ≤ n)
    (table : Binary.Transition (Fin n)) (ok : firstCellError format working table = none)
    (q : Fin working) (read : Bool) : Fin format.radix :=
  let state := q.castLE bound
  have active : state.val < working := q.isLt
  have check := validCell ok state read
  match entry : table state read with
  | none => False.elim (by simp [cellError, entry, active] at check)
  | some action =>
    have fits : action.next.val < format.capacity := by
      by_cases h : action.next.val < format.capacity
      · exact h
      · simp [cellError, entry, active, h] at check
    ⟨RowFormat.encode (.ofBinaryAction action), format.encode_lt _ fits⟩

def digits {n : Nat} (format : RowFormat) (working : Nat) (bound : working ≤ n)
    (table : Binary.Transition (Fin n)) (ok : firstCellError format working table = none) :
    List (Fin format.radix) :=
  (List.finRange (2 * working)).map fun i => digit format working bound table ok (stateAt i) (bitAt i)

end BinaryTable

open BinaryTable

/-- A working state must have an action on each bit, and every state outside
the working boundary must have no action. After checking the boundary, report
the first invalid entry in increasing state order, with false before true. -/
def Machine.ofBinaryTable {n : Nat} (format : RowFormat) (workingStates : Nat)
    (table : Binary.Transition (Fin n)) : Except BinaryTableError (Machine format) :=
  if bound : workingStates ≤ n then
    match checked : firstCellError format workingStates table with
    | some problem => .error problem
    | none => .ok ⟨workingStates, format.pack (digits format workingStates bound table checked)⟩
  else .error (.workingBoundaryOutOfRange workingStates n)

private theorem cellError_none_iff {n : Nat} (format : RowFormat) (working : Nat)
    (table : Binary.Transition (Fin n)) (q : Fin n) (read : Bool) :
    cellError format working table q read = none ↔
      if q.val < working then ∃ action, table q read = some action ∧ action.next.val < format.capacity
      else table q read = none := by
  cases entry : table q read with
  | none => by_cases h : q.val < working <;> simp [cellError, entry, h]
  | some a =>
    by_cases h : q.val < working <;> by_cases fits : a.next.val < format.capacity <;>
      simp [cellError, entry, h, fits]

/-- A partial transition table can be packed exactly when the working boundary
fits, each working row has a representable action, and all other rows are empty. -/
theorem Machine.ofBinaryTable_succeeds_iff {n : Nat} (format : RowFormat) (working : Nat)
    (table : Binary.Transition (Fin n)) :
    (∃ m, Machine.ofBinaryTable format working table = .ok m) ↔
      working ≤ n ∧ ∀ q read, if q.val < working then
        ∃ action, table q read = some action ∧ action.next.val < format.capacity
      else table q read = none := by
  constructor
  · rintro ⟨m, ok⟩
    unfold Machine.ofBinaryTable at ok
    split at ok
    next bound =>
      split at ok
      next => contradiction
      next checked =>
        exact ⟨bound, fun q read =>
          (cellError_none_iff ..).mp (validCell checked q read)⟩
    next => contradiction
  · rintro ⟨bound, rows⟩
    have checked : firstCellError format working table = none :=
      List.findSome?_eq_none_iff.mpr fun i _ =>
        (cellError_none_iff ..).mpr (rows (stateAt i) (bitAt i))
    unfold Machine.ofBinaryTable
    rw [dite_eq_left bound]
    split
    next _ found => simp_all
    next => exact ⟨_, rfl⟩

/-- A cell with an error is reported if all earlier cells are valid. The
index `2 * state + read.toNat` puts false before true at each state. -/
theorem Machine.ofBinaryTable_error_at {n : Nat} {format : RowFormat} {working : Nat}
    {table : Binary.Transition (Fin n)} {q : Fin n} {read : Bool} {error : BinaryTableError}
    (bound : working ≤ n)
    (bad : cellError format working table q read = some error)
    (earlier : ∀ (p : Fin n) (bit : Bool),
      2 * p.val + bit.toNat < 2 * q.val + read.toNat → cellError format working table p bit = none) :
    Machine.ofBinaryTable format working table = .error error := by
  have first : firstCellError format working table = some error := by
    unfold firstCellError
    rw [List.findSome?_eq_some_iff]
    let index := (cellIndex q read).val
    let cells := List.finRange (2 * n)
    have inRange : index < cells.length := by simpa only [cells, List.length_finRange] using (cellIndex q read).isLt
    have entry : cells[index] = cellIndex q read := by
      apply Fin.ext
      simp [cells, index, List.getElem_finRange]
    refine ⟨cells.take index, cellIndex q read, cells.drop (index + 1), ?_, ?_, ?_⟩
    · rw [← entry, List.getElem_cons_drop, List.take_append_drop]
    · simpa using bad
    · intro cell member
      obtain ⟨j, hj, value⟩ := List.mem_take_iff_getElem.mp member
      have val : cell.val = j := by
        rw [← value]
        simp [cells, List.getElem_finRange]
      apply earlier
      have state : (stateAt cell).val = j / 2 := by simp [stateAt, val]
      have bit : (bitAt cell).toNat = j % 2 := by
        unfold bitAt
        rw [val]
        by_cases h : j % 2 = 1
        · simp [h]
        · have zero : j % 2 = 0 := by omega
          simp [zero]
      simp only [state, bit]
      have prev : j < 2 * q.val + read.toNat := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      omega
  unfold Machine.ofBinaryTable
  rw [dite_eq_left bound]
  split
  · rename_i e h
    exact congrArg Except.error (Option.some.inj (h.symm.trans first))
  · rename_i h
    cases h.symm.trans first

private theorem digit_decode {n : Nat} (format : RowFormat) (working : Nat) (bound : working ≤ n)
    (table : Binary.Transition (Fin n)) (ok : firstCellError format working table = none)
    (q : Fin working) (read : Bool) :
    some (RowFormat.decode (digit format working bound table ok q read).val) =
      (table (q.castLE bound) read).map Row.ofBinaryAction := by
  unfold digit
  dsimp only
  split
  · rename_i h
    have impossible := validCell ok (q.castLE bound) read
    simp [cellError, h, q.isLt] at impossible
  · rename_i action h
    simp [h]

/-- A successful conversion preserves every entry. Natural labels outside
the finite input table have no transition. -/
theorem Machine.ofBinaryTable_correct {n : Nat} {format : RowFormat} {working : Nat}
    {table : Binary.Transition (Fin n)} {machine : Machine format}
    (ok : Machine.ofBinaryTable format working table = .ok machine) :
    machine.workingStates = working ∧ ∀ q read, machine.row? q read =
      if inRange : q < n then (table ⟨q, inRange⟩ read).map Row.ofBinaryAction else none := by
  unfold Machine.ofBinaryTable at ok
  split at ok
  next bound =>
    split at ok
    next error _ => cases ok
    next checked =>
      cases ok
      refine ⟨rfl, ?_⟩
      intro q read
      by_cases active : q < working
      · have input : q < n := Nat.lt_of_lt_of_le active bound
        let index := cellIndex ⟨q, active⟩ read
        have digitBound : index.val < (digits format working bound table checked).length := by
          simp [digits]
        have lookup := format.lookup_pack (digits format working bound table checked) index.val digitBound
        have readDigit : (digits format working bound table checked)[index.val] =
            digit format working bound table checked ⟨q, active⟩ read := by
          simp [digits, index]
        change (if h : q < working then some (RowFormat.decode
          ((format.pack (digits format working bound table checked)).lookup (2 * q + read.toNat))) else none) = _
        rw [dite_eq_left active, dite_eq_left input]
        change some (RowFormat.decode ((format.pack (digits format working bound table checked)).lookup index.val)) = _
        rw [lookup, readDigit]
        exact digit_decode format working bound table checked ⟨q, active⟩ read
      · by_cases input : q < n
        · have entry := validCell (format := format) (working := working) (table := table) checked ⟨q, input⟩ read
          cases h : table ⟨q, input⟩ read with
          | none => simp [Machine.row?, active, input, h]
          | some a => simp [cellError, h, active] at entry
        · simp [Machine.row?, active, input]
  next invalid => cases ok

theorem Machine.ofBinaryTable_canonical {n : Nat} {format : RowFormat} {working : Nat}
    {table : Binary.Transition (Fin n)} {machine : Machine format}
    (ok : Machine.ofBinaryTable format working table = .ok machine) :
    machine.table.Canonical (2 * machine.workingStates) := by
  unfold Machine.ofBinaryTable at ok
  split at ok
  next bound =>
    split at ok
    next => contradiction
    next checked =>
      cases ok
      simpa [digits] using format.pack_canonical (digits format working bound table checked)
  next => contradiction

/-- Compare a packed conversion with separately supplied rows from the original
transition table. Both read bits occur in order, including final zero rows. -/
theorem Machine.ofBinaryTable_sourceIdentity {n : Nat} {format : RowFormat} {working : Nat}
    {table : Binary.Transition (Fin n)} {machine : Machine format}
    (ok : Machine.ofBinaryTable format working table = .ok machine)
    (bound : working ≤ n) (rows : List Row)
    (source : rows.map some = (List.finRange (2 * working)).map fun i =>
      (table ((stateAt i).castLE bound) (bitAt i)).map Row.ofBinaryAction) :
    machine.table.SourceIdentity (2 * working) rows := by
  have count : rows.length = 2 * working := by simpa using congrArg List.length source
  refine ⟨by rw [← (Machine.ofBinaryTable_correct ok).1]; exact Machine.ofBinaryTable_canonical ok,
    count, ?_⟩
  intro i h
  have hi : i < 2 * working := count ▸ h
  have row := congrArg (fun l => l[i]?) source
  simp [h, hi] at row
  unfold Machine.ofBinaryTable at ok
  rw [dite_eq_left bound] at ok
  split at ok
  next => contradiction
  next checked =>
    cases ok
    rw [format.lookup_pack _ i (by simpa [digits] using hi)]
    apply Option.some.inj
    simpa [digits, hi, digit_decode] using
      (digit_decode format working bound table checked (stateAt ⟨i, hi⟩) (bitAt ⟨i, hi⟩)).trans row.symm

end OpenTuring.Machine.Packed
