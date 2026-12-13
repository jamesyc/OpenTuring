module
import OpenTuring.Verification.PackedReplay

open OpenTuring.Machine.Packed

/-- The false row loops; the true row moves right into terminal state 512. -/
def replayMachine : Machine ⟨10⟩ := Machine.ofLiteral ⟨10⟩ 1 (2049 * 4096 + 1)

def checkpoint : Configuration := ⟨0, 0, 2⟩
def terminal : Configuration := ⟨512, 0, 0⟩

example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 0 = some checkpoint := by
  replay_segment 1

example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 2 = some terminal := by
  replay_segment 1

example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 2 = some terminal := by
  replay_segment 8

/-- error: expected a positive chunk bound -/
#guard_msgs in
example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 0 = some checkpoint := by
  replay_segment 0

/--
error: replay endpoint was { state := 512, left := 0, right := 0 }, which does not match the goal
-/
#guard_msgs in
example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 2 = some checkpoint := by
  replay_segment 1

/-- error: machine halted before completing the chunk at offset 2 -/
#guard_msgs in
example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 3 = some terminal := by
  replay_segment 1

-- An uneven final segment must use the same checked endpoints and step count.
example : OpenTuring.PartialRun.advance (step (Machine.ofLiteral ⟨2⟩ 1 0)) blank 13 = some blank := by
  replay_segment 3 balanced

example : OpenTuring.PartialRun.advance (step replayMachine) checkpoint 0 = some checkpoint := by
  replay_segment 1 balanced

private def loop : StandardMachine := Machine.ofLiteral .standard 1 1

example : OpenTuring.PartialRun.advance (step loop) blank 17 = some blank := by
  replay_segment 4 balanced

example : OpenTuring.PartialRun.advance (step loop) blank 0 = some blank := by
  replay_segment 4
