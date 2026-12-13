module
public import OpenTuring.Machine.Offset
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

/-! Checked conversions between offset digits and packed semantic rows. The
formats assign different positions to the write/direction bits; offset digits
also reserve zero for an absent transition. Whole-machine agreement therefore
includes the working-state boundary, not merely equality of literal numerals. -/
@[expose] public section

namespace OpenTuring.Machine.Offset

variable {offsetFormat : Packed.RowFormat}

private theorem bit_toNat (n : Nat) : (bit n).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [bit, h]

/-- Convert a semantic packed action to the offset digit format, rejecting overflow. -/
def Row.fromPacked (action : Packed.Row) : Option (Row offsetFormat) :=
  transition action.write action.right action.next

/-- Zero denotes an absent transition. Nonzero digits decode through the semantic action. -/
def Row.toPacked (digit : Row offsetFormat) : Option Packed.Row :=
  if digit.val = 0 then none else
    let code := digit.val - 1
    some ⟨code / 4, bit code, bit (code / 2)⟩

theorem Row.fromPacked_some_iff {action : Packed.Row} {digit : Row offsetFormat} :
    Row.fromPacked action = some digit ↔
      digit.val = transitionCode action.write action.right action.next :=
  transition_some_iff

theorem Row.toPacked_fromPacked {action : Packed.Row} {digit : Row offsetFormat}
    (encoded : Row.fromPacked action = some digit) : Row.toPacked digit = some action := by
  have code := Row.fromPacked_some_iff.mp encoded
  rcases action with ⟨next, write, right⟩
  cases write <;> cases right <;>
    simp [Row.toPacked, code, transitionCode, bit, Nat.mul_comm 4 next] <;> omega

/-- Every nonzero offset digit encodes exactly the semantic action it decodes. -/
theorem Row.fromPacked_toPacked {digit : Row offsetFormat} {action : Packed.Row}
    (decoded : Row.toPacked digit = some action) : Row.fromPacked action = some digit := by
  unfold Row.toPacked at decoded
  split at decoded
  · contradiction
  · cases Option.some.inj decoded
    apply Row.fromPacked_some_iff.mpr
    simp only [transitionCode, bit_toNat]
    omega

/-- The first semantic row which cannot fit an offset digit. -/
structure RowEncodingError where
  rowIndex : Nat
  action : Packed.Row
  deriving DecidableEq, Repr

/-- Pack a finite ordered list of semantic actions. Failure reports its source index. -/
def Table.fromPackedRows (actions : List Packed.Row) : Except RowEncodingError (Table offsetFormat) :=
  match checked : actions.find? (fun a => decide (offsetFormat.radix ≤ transitionCode a.write a.right a.next)) with
  | some action => .error ⟨actions.findIdx (fun a => decide (offsetFormat.radix ≤ transitionCode a.write a.right a.next)), action⟩
  | none =>
    have fits (a : Packed.Row) (ha : a ∈ actions) : transitionCode a.write a.right a.next < offsetFormat.radix := by
      simpa using List.find?_eq_none.mp checked a ha
    .ok (Table.ofRows (actions.pmap (fun a h => ⟨transitionCode a.write a.right a.next, h⟩) fits))

private theorem digit_ofRows_succ (first : Row offsetFormat) (rest : List (Row offsetFormat)) (i : Nat) :
    digit (Table.ofRows (first :: rest)) (i + 1) = digit (Table.ofRows rest) i := by
  simp only [digit, Table.ofRows, List.foldr_cons]
  rw [Nat.pow_succ, Nat.mul_comm (offsetFormat.radix ^ i), ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide) : 0 < offsetFormat.radix), Nat.div_eq_of_lt first.isLt, Nat.zero_add]

private theorem digit_ofRows_lt (rows : List (Row offsetFormat)) (i : Nat) (hi : i < rows.length) :
    digit (Table.ofRows rows) i = rows[i].val := by
  induction rows generalizing i with
  | nil => contradiction
  | cons first rest ih =>
    cases i with
    | zero => exact digit_ofRows_zero first rest
    | succ i =>
      rw [digit_ofRows_succ]
      exact ih i (by simpa using hi)

private theorem digit_ofRows_ge (rows : List (Row offsetFormat)) (i : Nat) (hi : rows.length ≤ i) :
    digit (Table.ofRows rows) i = 0 := by
  induction rows generalizing i with
  | nil => simp [digit, Table.ofRows]
  | cons first rest ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact (digit_ofRows_succ first rest i).trans (ih i (by simpa using hi))

theorem Table.fromPackedRows_lookup {actions : List Packed.Row} {table : Table offsetFormat}
    (encoded : Table.fromPackedRows actions = .ok table) (i : Nat) (hi : i < actions.length) :
    digit table i = transitionCode actions[i].write actions[i].right actions[i].next := by
  unfold Table.fromPackedRows at encoded
  split at encoded
  · contradiction
  · cases encoded
    rw [digit_ofRows_lt]
    · rw [List.getElem_pmap]
    · simpa only [List.length_pmap] using hi

theorem Table.fromPackedRows_zero {actions : List Packed.Row} {table : Table offsetFormat}
    (encoded : Table.fromPackedRows actions = .ok table) (i : Nat) (hi : actions.length ≤ i) :
    digit table i = 0 := by
  unfold Table.fromPackedRows at encoded
  split at encoded
  · contradiction
  · cases encoded
    exact digit_ofRows_ge _ i (by simpa only [List.length_pmap] using hi)

/-- Every active packed row must be present and agree semantically; offset rows
outside the packed working-state boundary must be absent. -/
structure PackedAgreement {format : Packed.RowFormat} (packed : Packed.Machine format)
    (offset : Table offsetFormat) : Prop where
  active : ∀ (q : Nat) (hq : q < packed.workingStates) (read : Bool),
    row offset q read =
      let action := Packed.RowFormat.decode (packed.rowCode ⟨q, hq⟩ read)
      transitionCode action.write action.right action.next
  terminal : ∀ q, packed.workingStates ≤ q → ∀ read, row offset q read = 0

/-- Encode all working rows of a packed machine, checking the offset format's
representability constraint. Halting labels are not converted into active rows. -/
def Table.fromPacked {format : Packed.RowFormat} (packed : Packed.Machine format) :
    Except RowEncodingError (Table offsetFormat) :=
  Table.fromPackedRows (List.ofFn fun i : Fin (2 * packed.workingStates) =>
    Packed.RowFormat.decode (packed.table.lookup i.val))

theorem Table.fromPacked_agrees {format : Packed.RowFormat} {packed : Packed.Machine format}
    {offset : Table offsetFormat} (encoded : Table.fromPacked packed = .ok offset) : PackedAgreement packed offset := by
  constructor
  · intro q hq read
    have bound : 2 * q + read.toNat < 2 * packed.workingStates := by cases read <;> simp <;> omega
    have lookup := Table.fromPackedRows_lookup encoded (2 * q + read.toNat)
      (by simpa using bound)
    simpa only [row, Packed.Machine.rowCode, List.getElem_ofFn] using lookup
  · intro q hq read
    apply Table.fromPackedRows_zero encoded
    simpa using (show 2 * packed.workingStates ≤ 2 * q + read.toNat by omega)

/-- Configuration conversion preserves the state and both tape stacks. -/
def Config.toPacked (config : Config) : Packed.Configuration :=
  ⟨config.state, config.left, config.right⟩

private theorem push_split (n : Nat) : push (bit n) (n / 2) = n := by
  simp only [push, bit_toNat]
  omega

private def applyPackedRow (action : Packed.Row) (left right : Nat) : Packed.Configuration :=
  if action.right then
    ⟨action.next, push action.write left, right / 2⟩
  else
    ⟨action.next, left / 2, push (bit left) (push action.write (right / 2))⟩

private theorem offset_step_action {table : Table offsetFormat} {q left right : Nat} {action : Packed.Row}
    (edge : row table q (bit right) = transitionCode action.write action.right action.next) :
    (step table ⟨q, left, right⟩).map Config.toPacked = some (applyPackedRow action left right) := by
  rcases action with ⟨next, write, direction⟩
  cases direction with
  | false =>
    have moved := step_left edge (bit left) (left / 2) (right / 2)
    simpa only [push_split, Option.map_some, Config.toPacked, applyPackedRow, Bool.false_eq_true,
      ↓reduceIte] using congrArg (Option.map Config.toPacked) moved
  | true =>
    have moved := step_right edge left (right / 2)
    simpa only [push_split, Option.map_some, Config.toPacked, applyPackedRow, ↓reduceIte] using
      congrArg (Option.map Config.toPacked) moved

private theorem packed_step_action {format : Packed.RowFormat} (packed : Packed.Machine format)
    (q left right : Nat) (hq : q < packed.workingStates) :
    Packed.step packed ⟨q, left, right⟩ =
      some (applyPackedRow (Packed.RowFormat.decode (packed.rowCode ⟨q, hq⟩ (bit right))) left right) := by
  have active : ¬packed.workingStates ≤ q := by omega
  have written (n : Nat) : (decide (n % 2 = 1)).toNat = n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  simp only [Packed.step, active, ↓reduceIte, Packed.Machine.rowCode, bit_toNat,
    applyPackedRow, Packed.RowFormat.decode, push, written, bit_toNat]
  split <;> simp_all [Packed.Configuration.mk.injEq] <;> omega

/-- Agreement of semantic rows and terminal boundaries commutes with one step. -/
theorem PackedAgreement.step_map {format : Packed.RowFormat} {packed : Packed.Machine format}
    {offset : Table offsetFormat} (agreement : PackedAgreement packed offset) (config : Config) :
    (step offset config).map Config.toPacked = Packed.step packed config.toPacked := by
  rcases config with ⟨q, left, right⟩
  by_cases active : q < packed.workingStates
  · exact (offset_step_action (agreement.active q active (bit right))).trans
      (packed_step_action packed q left right active).symm
  · have stopped : packed.workingStates ≤ q := by omega
    simp only [step, agreement.terminal q stopped, Option.map_none, Packed.step, Config.toPacked,
      stopped, ↓reduceIte]

/-- Both evaluators perform exactly the same number of transitions. -/
theorem PackedAgreement.run_map {format : Packed.RowFormat} {packed : Packed.Machine format}
    {offset : Table offsetFormat} (agreement : PackedAgreement packed offset) (config : Config) (steps : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step offset) config steps).map Config.toPacked = OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step packed) config.toPacked steps :=
  OpenTuring.PartialRun.advance_map Config.toPacked agreement.step_map config steps

/-- The boundary agreement preserves and reflects termination, from any tape. -/
theorem PackedAgreement.halts_iff {format : Packed.RowFormat} {packed : Packed.Machine format}
    {offset : Table offsetFormat} (agreement : PackedAgreement packed offset) (config : Config) :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Offset.step offset) config ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step packed) config.toPacked := by
  exact
      OpenTuring.PartialRun.halts_map_iff Config.toPacked agreement.step_map config

end OpenTuring.Machine.Offset
