module
import OpenTuring.Verification.ZipperReplay

open OpenTuring.Machine.Binary.Terminal

private def walk : TM 1 := ⟨fun _ _ => .go false .right 0⟩
private def stop : TM 1 := ⟨fun _ _ => .halt true .left⟩

example : walk.zsteps 0 ZConfig.init = ZConfig.init := by replay_zipper 1

-- Even all-blank cells must be retained across chunk boundaries and a short tail.
example : walk.zsteps 7 ZConfig.init = ⟨some 0, 7, ⟨List.replicate 7 false, false, []⟩⟩ := by
  replay_zipper 3

-- Unlike partial packed runs, the zipper clock freezes after a halting transition.
example : stop.zsteps 13 ZConfig.init = ⟨none, -1, ⟨[], false, [true]⟩⟩ := by
  replay_zipper 4

/-- error: expected a positive chunk bound -/
#guard_msgs in
example : walk.zsteps 0 ZConfig.init = ZConfig.init := by replay_zipper 0

/-- error: replay endpoint does not match the goal -/
#guard_msgs in
example : walk.zsteps 1 ZConfig.init = ⟨some 0, 1, ⟨[], false, []⟩⟩ := by replay_zipper 1

/-- error: replay endpoint does not match the goal -/
#guard_msgs in
example : walk.zsteps 1 ZConfig.init = ⟨some 0, 0, ⟨[false], false, []⟩⟩ := by replay_zipper 1
