module
public import I3_276.Machine.SymbolicReplay
public import OpenTuring.RegisterMachine.Tape.DecoderFrame
@[expose] public section

open OpenTuring

namespace I3_276.VM
open OpenTuring.Machine.Packed

abbrev Instruction := OpenTuring.RegisterMachine.Instruction Nat String

open OpenTuring.RegisterMachine.DecoderFrame (UnaryLayout)

export OpenTuring.RegisterMachine.DecoderFrame (Registers «variables»)

/-- Machine-owned literal control labels. Reusable callers can use the checked
binary parser in `DecoderFrame` instead. -/
def controlBits (pc : String) : List Bool := pc.toList.map (· == '1')

@[simp] theorem controlBits_length (pc : String) : (controlBits pc).length = pc.length := by
  simp [controlBits, String.length_toList]

def layout : UnaryLayout := ⟨78,controlBits "101111100",11,true⟩

/-- The historical decoder uses minimum-width padding. -/
abbrev frame (pc : String) (width : Nat) (rs : Registers) :=
  layout.frameAtLeast (controlBits pc) width rs

abbrev frameNames (pc : List Char) (width : Nat) (rs : Registers) :=
  layout.frameAtLeast (pc.map (· == '1')) width rs

theorem frameNames_eq (pc n rs) : frameNames pc n rs = frame (String.ofList pc) n rs := by
  simp [frameNames, frame, controlBits]

def checkStop (src : WordConfig) : Bool :=
  match replay 500 src with
  | none => false
  | some out => out.q == 276

end I3_276.VM
