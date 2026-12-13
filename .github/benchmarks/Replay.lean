module
import OpenTuring.Verification.PackedReplay
open OpenTuring.Machine.Packed

-- Run in separate processes. Append `balanced` to the last line for the alternative join tree.
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 0

def machine : StandardMachine := .ofLiteral .standard 1 (3 + 3 * 2048)

theorem sweep :
    OpenTuring.PartialRun.advance (step machine) blank 4096 = some ⟨0, 2^4096 - 1, 0⟩ := by
  replay_segment 16
