/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.SymbolicTape
public import OpenTuring.Machine.Tape.SymbolicTrace
@[expose] public section

namespace Berkeley_279.Native

open Berkeley_279.Machine
open OpenTuring.Machine.Tape

export OpenTuring.Machine.Tape (insertOne normalizeSide samePose insertOne_pack normalizeSide_pack samePose_decode)
abbrev Trace := OpenTuring.Machine.Tape.Trace symStep
abbrev FirstTrace := OpenTuring.Machine.Tape.FirstTrace symStep

theorem Trace.realizes {a b} (h : Trace a b) : Realizes a b :=
  OpenTuring.Machine.Tape.Trace.realizes symStep_sound h

/-- Stop at the next root or halt. -/
abbrev replay := OpenTuring.PartialRun.searchAfterFirst symStep (fun t => t.q == 106 || t.q == 282)

theorem replay_sound {n : Nat} {c t : WordConfig} (h : replay n c = some t) : Realizes c t :=
  Trace.realizes (searchAfterFirst_trace h)

end Berkeley_279.Native
