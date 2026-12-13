module
public import OpenTuring.Machine.Packed.SymbolicTable
public import OpenTuring.Machine.Correspondence

/-! Execution of a symbolic table agrees with the packed machine at every time. -/
@[expose] public section
namespace OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- Forget only the proof that the control label belongs to the finite table. -/
def forgetLabel {m : Machine format} {start : Nat}
    (c : Binary.Configuration (StateLabel m start)) : Binary.Configuration Nat :=
  ⟨c.state.val, c.tape⟩

private theorem step_forgetLabel (m : Machine format) (start : Nat)
    (c : Binary.Configuration (StateLabel m start)) :
    (Binary.step (symbolicTable m start) c).map forgetLabel =
      Binary.step (Correspondence.transition m) (forgetLabel c) := by
  unfold Binary.step symbolicTable Correspondence.transition
  dsimp only [forgetLabel]
  split <;> rename_i entry <;> (conv_rhs => rw [entry]) <;> rfl

theorem step_symbolicTable (m : Machine format) (start : Nat)
    (c : Binary.Configuration (StateLabel m start)) :
    (Binary.step (symbolicTable m start) c).map (Correspondence.packConfiguration ∘ forgetLabel) =
      step m (Correspondence.packConfiguration (forgetLabel c)) := by
  rw [← Option.map_map, step_forgetLabel, Correspondence.step_pack]

theorem run_symbolicTable (m : Machine format) (start : Nat)
    (c : Binary.Configuration (StateLabel m start)) (n : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step (symbolicTable m start)) c n).map
      (Correspondence.packConfiguration ∘ forgetLabel) =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (Correspondence.packConfiguration (forgetLabel c)) n := by

  exact PartialRun.advance_map _ (step_symbolicTable m start) c n

/-- The symbolic table is absent at exactly the same transition count. -/
theorem haltsAfter_symbolicTable_iff (m : Machine format) (start : Nat)
    (c : Binary.Configuration (StateLabel m start)) (n : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step (symbolicTable m start)) c n ≠ none ∧
      OpenTuring.PartialRun.advance (Binary.step (symbolicTable m start)) c (n + 1) = none) ↔
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (Correspondence.packConfiguration (forgetLabel c)) n ≠ none ∧
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (Correspondence.packConfiguration (forgetLabel c)) (n + 1) = none) := by
  simp only [← run_symbolicTable, ne_eq, Option.map_eq_none_iff]

end OpenTuring.Machine.Packed
