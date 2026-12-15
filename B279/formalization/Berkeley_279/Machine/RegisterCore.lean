/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.Frame
public import Berkeley_279.Machine.LocalTrace
public import OpenTuring.RegisterMachine.Tape.PackedDecoder
@[expose] public section

namespace Berkeley_279.Native.RegisterCore

open OpenTuring.RegisterMachine.DecoderFrame (PackedDecoder)
export OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder (Mode input output growth)

def startQ (m : Mode) (r : Nat) : Nat :=
  if m = .inc then 8 + r else 18 + r

def endQ : Mode → Nat | .zero => 28 | _ => 27

def decoder : PackedDecoder .standard where
  machine := Berkeley_279.Machine.mirrorMachine
  straightRows := straightRows
  carryStates := [5]
  layout := layout
  width := 55
  positive := by decide
  startQ := startQ
  endQ := endQ
  coreFuel := 119
  headerFuel := 200

/-- The register microprogram has one positive, one zero and one increment
case per register. The unexamined control word can be put back afterward. -/
theorem all_cases : ∀ (m : Mode) (r : Fin 9), decoder.checkCase m r = true := by
  intro m
  cases m <;> decide +kernel

end Berkeley_279.Native.RegisterCore
