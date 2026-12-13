module
import OpenTuring.Machine.Offset.Packed

set_option warningAsError true

assert_not_imported OpenTuring.Theory.ZF.Axioms Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Machine
open OpenTuring.Machine.Offset

-- Two working states use both move directions and both written symbols.
-- State 2 is terminal. This uses a two-state-bit packed format, not the default.
private def packed : Packed.Machine ⟨2⟩ := Packed.Machine.ofLiteral ⟨2⟩ 2 43335
private def offset : Table OpenTuring.Machine.Packed.RowFormat.standard :=
  Table.ofRows (format := OpenTuring.Machine.Packed.RowFormat.standard) [⟨8, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩]

private theorem converted : Table.fromPacked packed = .ok offset := rfl
private theorem agreement : PackedAgreement packed offset := Table.fromPacked_agrees converted

example (initial : Config) (steps : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step offset) initial steps).map Config.toPacked = OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step packed) initial.toPacked steps :=
  agreement.run_map initial steps

example (initial : Config) : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Offset.step offset) initial ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step packed) initial.toPacked :=
  agreement.halts_iff initial

example : step offset ⟨0, 3, 0⟩ = some ⟨1, 7, 0⟩ := by decide
example : step offset ⟨0, 3, 1⟩ = some ⟨1, 1, 1⟩ := by decide
example : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Offset.step offset) ⟨0, 0, 0⟩ := ⟨2, ⟨2, 2, 0⟩, by decide, by decide⟩

-- Offset zero is an absent row. Its offset also excludes the largest packed action.
example : Row.toPacked (offsetFormat := OpenTuring.Machine.Packed.RowFormat.standard) ⟨0, by decide⟩ = none := by decide
example : Row.fromPacked (offsetFormat := OpenTuring.Machine.Packed.RowFormat.standard) ⟨511, true, true⟩ = none := by decide
example : (Row.fromPacked (offsetFormat := OpenTuring.Machine.Packed.RowFormat.standard) ⟨511, false, true⟩).map Fin.val = some 2047 := by decide
example : Row.toPacked (offsetFormat := OpenTuring.Machine.Packed.RowFormat.standard) ⟨2047, by decide⟩ = some ⟨511, false, true⟩ := by decide
example : Table.fromPackedRows (offsetFormat := OpenTuring.Machine.Packed.RowFormat.standard) [⟨0, false, false⟩, ⟨511, true, true⟩] =
    .error ⟨1, ⟨511, true, true⟩⟩ := rfl

example (actions : List Packed.Row) (encoded : Table.fromPackedRows actions = .ok offset)
    (i : Nat) (inRange : i < actions.length) :
    digit offset i = transitionCode actions[i].write actions[i].right actions[i].next :=
  Table.fromPackedRows_lookup encoded i inRange

-- A hole inside the active region does not meet the agreement contract.
example : ¬PackedAgreement packed (Table.ofBits (format := OpenTuring.Machine.Packed.RowFormat.standard) 0) := by
  intro compatible
  have invalid := compatible.active 0 (by decide) false
  change 0 = 8 at invalid
  contradiction

-- An offset transition beyond the packed terminal boundary is also rejected.
private def extraRow : Table OpenTuring.Machine.Packed.RowFormat.standard :=
  Table.ofRows (format := OpenTuring.Machine.Packed.RowFormat.standard) [⟨8, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨1, by decide⟩]
example : ¬PackedAgreement packed extraRow := by
  intro compatible
  have invalid := compatible.terminal 2 (by decide) false
  change 1 = 0 at invalid
  contradiction

-- The offset representation itself is format-indexed, including widths smaller
-- and larger than the historical eleven-bit format.
example : transition (format := ⟨0⟩) false true 0 = some ⟨3, by decide⟩ := rfl
example : transition (format := ⟨0⟩) true true 0 = none := rfl
example : (transition (format := ⟨12⟩) true false 3000).map Fin.val = some 12002 := rfl
example : rowFast (Table.ofRows (format := ⟨12⟩) [⟨12002, by decide⟩]) 0 false = 12002 := rfl
