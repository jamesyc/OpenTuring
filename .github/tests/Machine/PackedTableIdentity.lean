module
import OpenTuring.Machine.Packed.Table

open OpenTuring.Machine.Packed

private def clean := Machine.ofLiteral .standard 1 0
private def padded := Machine.ofLiteral .standard 1 (2 ^ 22)

example : clean.table.Canonical 2 ∧ ¬padded.table.Canonical 2 := by decide
example (read : Bool) : clean.row? 0 read = padded.row? 0 read := by cases read <;> rfl

example : clean.SourceIdentity [(⟨0, false, false⟩, ⟨0, false, false⟩)] :=
  Machine.ofTransitions_sourceIdentity rfl

example : RowFormat.packRows .standard [⟨0, false, false⟩, ⟨512, false, false⟩] =
    .error ⟨1, 512, 512⟩ := rfl

example : (Machine.checkLiteral .standard 1 (2^22 - 1)).isOk := by decide
example : (Machine.checkLiteral .standard 0 0).isOk := by decide

private def overflow? {α : Type} : Except LiteralOverflow α → Option LiteralOverflow
  | .error e => some e
  | .ok _ => none

example : overflow? (Machine.checkLiteral .standard 1 (3 * 2^22)) = some ⟨2, 3⟩ := by decide
