module
import OpenTuring.RegisterMachine.Tape.PackedDecoder

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape OpenTuring.Machine.Tape.PackedHeader
open OpenTuring.RegisterMachine.DecoderFrame

-- This consumer chooses its own row format, width and layout without a
-- machine-specific wrapper. Entry framing does not certify table behavior.
private def decoder : PackedDecoder ⟨2⟩ where
  machine := Machine.ofLiteral ⟨2⟩ 1 0
  straightRows := []
  carryStates := []
  layout := ⟨0, [true], 2, true⟩
  width := 3
  positive := by decide
  startQ := fun _ _ => 0
  endQ := fun _ => 0
  coreFuel := 0
  headerFuel := 0

example (rs : Registers) :
    extend (decoder.entry id [false, true]).window []
      (List.replicate 2 (.bit true) ++ decoder.file rs) =
      decoder.frameNames id [false, true] 5 rs :=
  decoder.entry_frame id [false, true] rs 2 (by decide)

example : decoder.jumpCheck id [true, true, true, true] [] = false := by decide +kernel

example : decoder.checkCase .inc 1 = false := by decide +kernel
