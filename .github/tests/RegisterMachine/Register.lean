module
import OpenTuring.RegisterMachine.Basic
import OpenTuring.RegisterMachine.Checkpoints
import OpenTuring.Machine.Checkpoints
import OpenTuring.RegisterMachine.JumpPath

set_option warningAsError true in
assert_not_imported OpenTuring.Machine.Packed

open OpenTuring.RegisterMachine
open OpenTuring.PartialRun (Schedule)

private def counter : Program (Fin 1) (Fin 2) := fun pc =>
  if pc = 0 then .inc 0 1 else .jmp 0

private def start : State (Fin 1) (Fin 2) := ⟨0, fun _ => 0⟩
private def finish : State (Fin 1) (Fin 2) := ⟨0, fun _ => 1⟩

private def checkpoints : Schedule (State (Fin 1) (Fin 2)) :=
  [(1, ⟨1, fun _ => 1⟩), (1, finish)]

private theorem checked : Schedule.Valid (step counter) start checkpoints :=
  Schedule.check_sound State.checkEq_sound (by decide)

example : OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step counter) start 2 = some finish := checked.advance_eq

example : OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step counter) start ↔ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step counter) finish := checked.halts_iff

example : Schedule.check (step counter) State.checkEq start [(2, start)] = false := by
  decide

private inductive Register where
  | input | count

example (x y : State Register (Fin 2))
    (h : x.checkEqOn [.input, .count] y = true) : x = y :=
  State.checkEqOn_sound (fun r => by cases r <;> simp) x y h

private inductive Label where
  | start | count | missing
  deriving DecidableEq

private def jumpRows : Label → Option (Instruction Unit Label)
  | .start => some (.jmp .count)
  | .count => some (.inc () .missing)
  | .missing => none

example : followJumps jumpRows 1 .start = ⟨.count, .budget⟩ := rfl

example : followJumps jumpRows 2 .start = ⟨.count, .nonJump⟩ := rfl

example : followJumps jumpRows 1 .missing = ⟨.missing, .missing⟩ := rfl

example : ∃ n, OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step (fun pc => (jumpRows pc).getD .halt)) ⟨.start, fun _ => 3⟩ n =
    some ⟨.count, fun _ => 3⟩ :=
  (followJumps_spec jumpRows (fun _ => True) (fun {_ _} _ _ => trivial) 1 .start trivial).2.run
    _ (fun {_ _} _ row => by simp [row]) _
