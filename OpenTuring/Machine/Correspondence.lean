module

public import OpenTuring.Machine.Binary.TapeEncoding
public import OpenTuring.Machine.Packed.BinaryTable

open OpenTuring.Machine.Binary.TapeEncoding (packHalf packHalf_head packHalf_tail)

open OpenTuring.Encoding.Bits

/-! The packed and tape-based semantics agree at every step of a run. -/

@[expose] public section

namespace OpenTuring.Machine.Correspondence

variable {format : Packed.RowFormat}

/-- Encode the tape, including the scanned cell as bit zero of the right half. -/
def packConfiguration (c : Binary.Configuration Nat) : Packed.Configuration :=
  ⟨c.state, packHalf c.tape.left, packHalf c.tape.right₀⟩

/-- Read the packed table as a binary transition function. A state outside the
working table has an undefined transition on both symbols. -/
def transition (m : Packed.Machine format) : Binary.Transition Nat := fun state read =>
  (m.row? state read).map fun action =>
    ⟨action.write, if action.right then .right else .left, action.next⟩

private theorem toNat_decide_mod_two (n : Nat) :
    (decide (n % 2 = 1)).toNat = n % 2 := by
  by_cases h : n % 2 = 1
  · simp [h]
  · simp [h]; omega

/-- One write-and-move transition commutes with packing, including undefined entries. -/
theorem step_pack (m : Packed.Machine format) (c : Binary.Configuration Nat) :
    (Binary.step (transition m) c).map packConfiguration = Packed.step m (packConfiguration c) := by
  obtain ⟨state, head, left, right⟩ := c
  by_cases active : state < m.workingStates
  · have working := Nat.not_le_of_lt active
    simp only [Binary.step, transition, Packed.Machine.row?, dite_eq_left active, Option.map_some,
      Packed.Machine.rowCode, Packed.RowFormat.decode,
      packConfiguration, Packed.step, _root_.Turing.Tape.right₀, ite_eq_right working,
      packHalf_head, packHalf_tail, _root_.Turing.ListBlank.head_cons, _root_.Turing.ListBlank.tail_cons]
    by_cases direction : m.table.lookup (2 * state + head.toNat) % 2 = 1 <;>
      simp [direction, _root_.Turing.Tape.write, _root_.Turing.Tape.move]
    · exact toNat_decide_mod_two _
    · erw [toNat_decide_mod_two (m.table.lookup (2 * state + head.toNat) / 2)]
      omega
  · simp [Binary.step, transition, Packed.Machine.row?, active, packConfiguration, Packed.step,
      Nat.le_of_not_gt active]

/-- At each transition count, the packed run is the image of the tape-based run. -/
theorem run_pack (m : Packed.Machine format) (c : Binary.Configuration Nat) (n : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step (transition m)) c n).map packConfiguration = OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration c) n := by

  exact PartialRun.advance_map packConfiguration (step_pack m) c n

/-- Halting after exactly n successful transitions is preserved in both directions.
The run has a configuration at n and is absent at n + 1. -/
theorem haltsAfter_iff (m : Packed.Machine format) (c : Binary.Configuration Nat) (n : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step (transition m)) c n ≠ none ∧
      OpenTuring.PartialRun.advance (Binary.step (transition m)) c (n + 1) = none) ↔
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration c) n ≠ none ∧
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration c) (n + 1) = none) := by
  simp only [← run_pack, ne_eq, Option.map_eq_none_iff]

/-- Embed finite control labels into naturals, with no action outside the input table. -/
def finiteTransition {n : Nat} (table : Binary.Transition (Fin n)) : Binary.Transition Nat :=
  fun q read =>
    if inRange : q < n then
      (table ⟨q, inRange⟩ read).map fun a => ⟨a.write, a.direction, a.next.val⟩
    else none

theorem transition_ofBinaryTable {n : Nat} {table : Binary.Transition (Fin n)}
    {working : Nat} {m : Packed.Machine format}
    (ok : Packed.Machine.ofBinaryTable format working table = .ok m) :
    transition m = finiteTransition table := by
  funext q read
  unfold transition finiteTransition
  rw [(Packed.Machine.ofBinaryTable_correct ok).2]
  by_cases inRange : q < n
  · rw [dite_eq_left inRange, dite_eq_left inRange]
    cases table ⟨q, inRange⟩ read with
    | none => rfl
    | some a =>
      rcases a with ⟨write, direction, next⟩
      cases direction <;> rfl
  · rw [dite_eq_right inRange, dite_eq_right inRange]
    rfl

def finiteConfiguration {n : Nat} (c : Binary.Configuration (Fin n)) :
    Binary.Configuration Nat := ⟨c.state.val, c.tape⟩

private theorem step_finite {n : Nat} (table : Binary.Transition (Fin n))
    (c : Binary.Configuration (Fin n)) :
    (Binary.step table c).map finiteConfiguration =
      Binary.step (finiteTransition table) (finiteConfiguration c) := by
  unfold Binary.step
  change _ = (finiteTransition table c.state.val c.tape.head).map _
  rw [finiteTransition, dite_eq_left c.state.isLt]
  cases table c.state c.tape.head <;> rfl

/-- Every finite run of the source table agrees with its checked packed image. -/
theorem run_ofBinaryTable {n : Nat} {table : Binary.Transition (Fin n)}
    {working : Nat} {m : Packed.Machine format}
    (ok : Packed.Machine.ofBinaryTable format working table = .ok m)
    (c : Binary.Configuration (Fin n)) (steps : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step table) c steps).map (packConfiguration ∘ finiteConfiguration) =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration (finiteConfiguration c)) steps := by
  rw [← Option.map_map]
  change ((OpenTuring.PartialRun.advance (Binary.step table) c steps).map finiteConfiguration).map
    packConfiguration = _
  rw [OpenTuring.PartialRun.advance_map finiteConfiguration (step_finite table)]
  rw [← transition_ofBinaryTable ok]
  exact run_pack m (finiteConfiguration c) steps

/-- The checked encoding preserves the exact number of successful steps before halting. -/
theorem haltsAfter_ofBinaryTable_iff {n : Nat} {table : Binary.Transition (Fin n)}
    {working : Nat} {m : Packed.Machine format}
    (ok : Packed.Machine.ofBinaryTable format working table = .ok m)
    (c : Binary.Configuration (Fin n)) (steps : Nat) :
    (OpenTuring.PartialRun.advance (Binary.step table) c steps ≠ none ∧ OpenTuring.PartialRun.advance (Binary.step table) c (steps + 1) = none) ↔
      (OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration (finiteConfiguration c)) steps ≠ none ∧
        OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) (packConfiguration (finiteConfiguration c)) (steps + 1) = none) := by
  simp only [← run_ofBinaryTable ok, ne_eq, Option.map_eq_none_iff]

end OpenTuring.Machine.Correspondence
