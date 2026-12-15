module
public import OpenTuring.Machine.Binary.Terminal.Packed
public import OpenTuring.Machine.Packed.Table

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

variable {N : Nat} {format : Packed.RowFormat}

/-- Compile a terminal transition function, preserving its final action.
The terminal label is represented by the first number outside the working
table, and must fit the format whenever a row targets it. -/
def TM.toPacked? (M : TM N) (format : Packed.RowFormat) :
    Except Packed.RowFormat.PackRowsError (Packed.Machine format) :=
  Packed.Machine.ofTransitions format
    (List.ofFn fun q => ((M.trans q false).packedRow, (M.trans q true).packedRow))

theorem TM.toPacked?_correct {M : TM N} {m : Packed.Machine format}
    (ok : M.toPacked? format = .ok m) :
    PackedAgreement M m ∧ m.table.Canonical (2 * m.workingStates) := by
  unfold toPacked? at ok
  obtain ⟨working, row⟩ := Packed.Machine.ofTransitions_correct ok
  have count : m.workingStates = N := by simpa using working
  refine ⟨⟨count, ?_⟩, (Packed.Machine.ofTransitions_sourceIdentity ok).canonical⟩
  intro q b
  have h := row q.val (by simp) b
  have active : q.val < m.workingStates := count ▸ q.isLt
  have inverse (x : Nat) : Packed.RowFormat.encode (Packed.RowFormat.decode x) = x := by
    simp only [Packed.RowFormat.encode, Packed.RowFormat.decode]
    have bit (y : Nat) : (decide (y % 2 = 1)).toNat = y % 2 := by
      by_cases one : y % 2 = 1
      · simp [one]
      · simp [one]; omega
    rw [bit, bit]; omega
  have code := congrArg (Option.map Packed.RowFormat.encode) h
  cases b <;> simpa [Packed.Machine.row?, active, Packed.Machine.rowCode,
    inverse] using code

end OpenTuring.Machine.Binary.Terminal
