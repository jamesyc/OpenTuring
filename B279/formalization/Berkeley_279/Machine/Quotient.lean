module
public import Berkeley_279.Machine.Bindings
public import Berkeley_279.Machine.QuotientData
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
public import OpenTuring.Verification.VerifyInterval
@[expose] public section

namespace Berkeley_279.Machine

open OpenTuring.Machine.Packed

/-- Map allocated states to their verified equivalence classes, and every
terminal source label to the designated terminal target label. -/
def quotientState (q : Nat) : Nat :=
  if q < 282 then quotientClasses[q]?.getD 279 else 279

def quotientConfiguration (c : Configuration) : Configuration :=
  ⟨quotientState c.state, c.left, c.right⟩

theorem prequotient_working_states : prequotientMachine.workingStates = 282 := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem prequotient_binding :
    prequotientLiteral.size = 564 ∧ quotientClasses.size = 282 ∧
    (prequotientLiteral.toList.zipIdx.all fun (row, i) =>
      prequotientMachine.table.lookup i == row) = true ∧
    (prequotientLiteral.toList.all fun row => row / 4 ≤ 282) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem quotient_active_checked : ∀ q : Fin 282, quotientState q.val < 279 := by
  decide +kernel

/-- The quotient preserves and reflects the distinction between a working
state and a terminal state, for all natural state labels. -/
theorem quotient_active_iff (q : Nat) : q < 282 ↔ quotientState q < 279 := by
  by_cases h : q < 282
  · exact ⟨fun _ => quotient_active_checked ⟨q, h⟩, fun _ => h⟩
  · simp [quotientState, h]

/-- Linear indexing makes the finite row checks independent and bounded. -/
def quotientRowCheck (i : Nat) : Bool :=
  let q := i / 2
  let b := i % 2
  let oldRow := prequotientMachine.table.lookup (2 * q + b)
  let newRow := machine.table.lookup (2 * quotientState q + b)
  decide (newRow % 2 = oldRow % 2 ∧
    newRow / 2 % 2 = oldRow / 2 % 2 ∧
    newRow / 4 = quotientState (oldRow / 4))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
verify_interval quotientRowsChecked 0 564 32 using quotientRowCheck

/-- All 564 transitions respect the quotient: the tape action is unchanged
and the destination is the class of the original destination. -/
theorem quotient_rows : ∀ (q : Fin 282) (b : Fin 2),
    let oldRow := prequotientMachine.table.lookup (2 * q.val + b.val)
    let newRow := machine.table.lookup (2 * quotientState q.val + b.val)
    newRow % 2 = oldRow % 2 ∧
    newRow / 2 % 2 = oldRow / 2 % 2 ∧
    newRow / 4 = quotientState (oldRow / 4) := by
  intro q b
  have qr := q.isLt
  have br := b.isLt
  have checked := quotientRowsChecked (2 * q.val + b.val) (Nat.zero_le _) (by omega)
  have div : (2 * q.val + b.val) / 2 = q.val := by omega
  have mod : (2 * q.val + b.val) % 2 = b.val := by omega
  simpa only [quotientRowCheck, div, mod, decide_eq_true_eq] using checked

/-- This is an unrestricted one-step commuting theorem. No assumptions on
register encodings, padding, reachable addresses, or tape contents are used. -/
theorem quotient_step (c : Configuration) :
    (step prequotientMachine c).map quotientConfiguration =
      step machine (quotientConfiguration c) := by
  rcases c with ⟨q, left, right⟩
  by_cases active : q < 282
  · have targetActive := (quotient_active_iff q).mp active
    have oldActive : ¬282 ≤ q := Nat.not_le_of_gt active
    have newActive : ¬279 ≤ quotientState q := Nat.not_le_of_gt targetActive
    have rows := quotient_rows ⟨q, active⟩ ⟨right % 2, Nat.mod_lt _ (by decide)⟩
    simp only at rows
    simp only [step, quotientConfiguration, prequotient_working_states, working_states,
      oldActive, newActive, ↓reduceIte]
    simp only [rows.1, rows.2.1, rows.2.2]
    split <;> rfl
  · have oldTerminal : 282 ≤ q := Nat.le_of_not_gt active
    have newTerminal : quotientState q = 279 := by simp [quotientState, active]
    simp only [step, quotientConfiguration, prequotient_working_states, working_states,
      oldTerminal, newTerminal, Nat.le_refl, ↓reduceIte, Option.map_none]

/-- Every finite computation projects to exactly the same number of steps. -/
theorem quotient_run (c : Configuration) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step prequotientMachine) c n).map quotientConfiguration =
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (quotientConfiguration c) n :=
  OpenTuring.PartialRun.advance_map quotientConfiguration quotient_step c n

/-- The three exact state identifications preserve and reflect halting. -/
theorem quotient_halting_iff (c : Configuration) :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step prequotientMachine) c ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) (quotientConfiguration c) :=
  OpenTuring.PartialRun.halts_map_iff quotientConfiguration quotient_step c

theorem quotient_blank : quotientConfiguration blank = blank := by decide +kernel

theorem blank_quotient_halting_iff :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step prequotientMachine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank := by
  simpa only [quotient_blank] using quotient_halting_iff blank

end Berkeley_279.Machine
