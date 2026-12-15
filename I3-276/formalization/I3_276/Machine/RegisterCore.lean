module
public import I3_276.Machine.Frame
public import I3_276.Machine.LocalTrace
public import OpenTuring.RegisterMachine.Tape.PackedDecoder
@[expose] public section

namespace I3_276.VM.RegisterCore

open OpenTuring.RegisterMachine.DecoderFrame (PackedDecoder)
export OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder (Mode input output growth)

def startQ (m : Mode) (r : Nat) : Nat :=
  (if m = .inc then [56,22,36,51,63,19,31,45,42,57,34]
    else [28,43,10,14,25,23,37,52,18,30,44])[r]?.getD 276

def endQ : Mode → Nat | .zero => 71 | _ => 83

def decoder : PackedDecoder .standard where
  machine := I3_276.Shared.machine
  straightRows := straightRows
  carryStates := [76]
  layout := layout
  width := 64
  positive := by decide
  startQ := startQ
  endQ := endQ
  coreFuel := 119
  headerFuel := 200

/-- The register microprogram has one positive, one zero and one increment
case per register. The unexamined control word can be put back afterward. -/
theorem all_cases : ∀ (m : Mode) (r : Fin 11), decoder.checkCase m r = true := by
  intro m
  cases m <;> decide +kernel

end I3_276.VM.RegisterCore
