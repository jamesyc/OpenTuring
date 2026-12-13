module
public import I3_276.Machine.SymbolicTape
public import OpenTuring.Machine.Tape.SymbolicTrace
@[expose] public section

namespace I3_276.VM

open I3_276.Shared
open OpenTuring.Machine.Tape

export OpenTuring.Machine.Tape (insertOne normalizeSide samePose insertOne_pack normalizeSide_pack samePose_decode)
abbrev Trace := OpenTuring.Machine.Tape.Trace symStep
abbrev FirstTrace := OpenTuring.Machine.Tape.FirstTrace symStep

theorem Trace.realizes {a b} (h : Trace a b) : Realizes a b :=
  OpenTuring.Machine.Tape.Trace.realizes symStep_sound h

/-- Stop at the next root or halt. -/
abbrev replay := OpenTuring.PartialRun.searchAfterFirst symStep (fun t => t.q == 78 || t.q == 276)

theorem replay_sound {n : Nat} {c t : WordConfig} (h : replay n c = some t) : Realizes c t :=
  Trace.realizes (searchAfterFirst_trace h)

end I3_276.VM
