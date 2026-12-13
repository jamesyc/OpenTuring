module
public import ZF159.Machine.Program
public import ZF159.Machine.Table
public import OpenTuring.RegisterMachine.Decoder.Image
public import OpenTuring.RegisterMachine.Tape.UnaryDecoder

@[expose] public section
namespace ZF159
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.Machine.Binary.Terminal

/-- Left-moving chains index the eight physical registers. -/
def hardware : LeftShiftArithHW 159 8 where
  root := 88
  copy0 := 43
  copy1 := 2
  delBegin := 3
  delTest := 4
  retS := 6
  retZ := 7
  gateArith := 5
  readSuccess := 26
  readZero := 27
  chainI j := if j = 0 then 43 else if h : j + 7 < 159 then ⟨j + 7, h⟩ else 0
  chainD j := if j = 0 then 3 else if h : j + 16 < 159 then ⟨j + 16, h⟩ else 0
  winWidth := 39
  homeGuard := [false, true, true, true, true, true, true, false]

theorem hardware_valid : hardware.checkArithHW machine = true := by decide +kernel

def live (_ : PC) := true

/-- Check the decoded instruction before constructing the total program. -/
def siteCheck : Nat → Bool :=
  (hardware.decoderChecks machine 169 path).checkImageSite instruction? live

end ZF159
