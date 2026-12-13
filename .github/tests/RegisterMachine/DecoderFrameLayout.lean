module
import OpenTuring.RegisterMachine.Tape.DecoderFrame

open OpenTuring.RegisterMachine.DecoderFrame

private def forward : UnaryLayout := ⟨3, [false, true], 2, false⟩
private def backward : UnaryLayout := { forward with descending := true }

example : forward.registers = [0, 1] := rfl
example : backward.registers = [1, 0] := rfl
example (rs : Nat → Nat) : forward.values rs 7 2 = 7 := rfl
example (rs : Nat → Nat) : backward.values rs 7 0 = rs 0 := rfl

open OpenTuring.Machine.Tape

-- Noncontiguous and nonnumeric register names, custom order and delimiters.
private def named : Schema String where
  root := 5
  right := false
  rear := [.bit true]
  beforeControl := [.bit false]
  padding := false
  afterControl := [.bit true]
  registers := ["output", "input"]
  beforeRegister _ := [.bit true]
  afterRegister _ := [.bit false]
  suffix := [.bit true, .bit true]

example : parseBits "0101" = .ok [false, true, false, true] := rfl
example : parseBits "01x1" = .error (.invalidBit 2 'x') := rfl
example : named.frameBits [true, false, true] 2 (fun _ => []) =
    .error (.controlTooWide 3 2) := rfl
example : named.frameText "0x" 2 (fun _ => []) =
    .error (.invalidBit 1 'x') := rfl
example : (named.frame (width := 2) ⟨[true], by decide⟩ (fun _ => []) : WordConfig) =
    ⟨5, false, [.bit true], [.bit false, .bit true, .bit false, .bit true,
      .bit true, .bit false, .bit true, .bit false, .bit true, .bit true]⟩ := rfl
