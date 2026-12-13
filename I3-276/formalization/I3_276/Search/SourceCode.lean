module
public import I3_276.Search.Compile
public import I3_276.Machine.Decoder
public import OpenTuring.RegisterMachine.JumpPath
@[expose] public section

namespace I3_276.Search

/-- The scheduler uses a different ordering of the eleven counter registers. -/
def role (r : Nat) : Nat := #[0,10,6,2,5,8,3,7,1,4,9][r]?.getD 11

open OpenTuring.RegisterMachine (followJumps)

abbrev jumpRows (i : Nat) := some (VM.Decoder.program i)

/-- Collapse up to four unconditional branches per edge. A longer chain
retains a jump operation and continues on the next source step. -/
def nextPC (i : Nat) : Nat := (followJumps jumpRows 4 i).label

abbrev JumpPath := OpenTuring.RegisterMachine.JumpPath jumpRows (· < VM.Decoder.count)

private theorem nextPC_spec (i : Nat) (inside : i < VM.Decoder.count) :
    nextPC i < VM.Decoder.count ∧ JumpPath i (nextPC i) := by
  apply OpenTuring.RegisterMachine.followJumps_spec jumpRows (· < VM.Decoder.count) _ 4 i inside
  intro start next _ row
  have valid := VM.Decoder.targets_valid start
  rw [show VM.Decoder.cmd start = .jmp next from Option.some.inj row] at valid
  exact valid

theorem nextPC_lt (i : Nat) (inside : i < VM.Decoder.count) : nextPC i < VM.Decoder.count :=
  (nextPC_spec i inside).1

theorem pcJumps (i : Nat) (inside : i < VM.Decoder.count) : JumpPath i (nextPC i) :=
  (nextPC_spec i inside).2

def encoded : OpenTuring.RegisterMachine.Instruction Nat Nat → OpenTuring.RegisterMachine.Instruction Nat Nat :=
  OpenTuring.RegisterMachine.Instruction.map role nextPC

/-- Source and physical instructions share address slots. There is no
second instruction table or address correspondence to validate. -/
def sourceCode : Code := ⟨0, VM.Decoder.count, fun i => some (encoded (VM.Decoder.cmd i))⟩

end I3_276.Search
