module
public import I3_276.Machine.Frame
public import I3_276.Machine.DecoderTable
public import OpenTuring.RegisterMachine.Renaming
public import OpenTuring.RegisterMachine.Decoder
@[expose] public section

open I3_276.Shared

namespace I3_276.VM.Decoder

/-- The directory has three levels. In a bit fragment the low six bits
give the length. The other bits are the binary digits of the fragment. -/
def edges (i : Nat) : Nat × Nat × Nat :=
  let top := pageRoot (i / 16)
  let mid := innerEdge ((top % 1024) * 4 + (i / 4) % 4)
  let leaf := leafEdge ((mid % 512) * 4 + i % 4)
  (top >>> 10, mid >>> 9, leaf)

def joinBits (x y : Nat) : Nat :=
  ((x >>> 6) + ((y >>> 6) <<< (x % 64))) * 64 + x % 64 + y % 64

def address (i : Nat) : Nat :=
  let (base, mid, leaf) := edges i
  joinBits (joinBits base (innerBits mid)) (leafBits (leaf >>> 9))

def addressParts (i : Nat) : Nat × Nat :=
  let packed := address i
  let width := packed % 64
  (width, (packed >>> 6) % 2^width)

def width (i : Nat) : Nat := (addressParts i).1

def word (i : Nat) : Nat := (addressParts i).2

/-- The first digit scanned by the literal machine is the low-order bit. -/
def digits (w : Nat) : Nat → List Char
  | 0 => []
  | n+1 => (if w % 2 = 0 then '0' else '1') :: digits (w/2) n

theorem digits_length (w n : Nat) : (digits w n).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [digits,ih]

def addrDigits (i : Nat) : List Char :=
  let parts := addressParts i
  digits parts.2 parts.1

theorem addrDigits_bound (i : Nat) : (addrDigits i).length ≤ 64 := by
  change (digits (word i) (width i)).length ≤ 64
  rw [digits_length]
  exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

def addr (i : Nat) : String := String.ofList (addrDigits i)

/-- Each target field encodes the sign in its low bit. -/
def target (i field : Nat) : Nat :=
  let mag := (field % 65536) / 2
  (if field % 2 = 0 then i + mag else i - mag) % count

/-- The first packed target is the positive branch of a counter test. -/
def cmd (i : Nat) : OpenTuring.RegisterMachine.Instruction Nat Nat :=
  let pattern := operation ((edges i).2.2 % 512)
  let reg := ((pattern >>> 2) % 16) % 11
  let dst := target i (pattern >>> 6)
  match pattern % 4 with
  | 1 => .jmp dst
  | 2 => .inc reg dst
  | 3 => .decNZ reg (target i (pattern >>> 22)) dst
  | _ => .halt

abbrev program : OpenTuring.RegisterMachine.Program Nat Nat := cmd

def decode : OpenTuring.RegisterMachine.Instruction Nat Nat → Instruction :=
  OpenTuring.RegisterMachine.Instruction.map id addr

def raw (i : Nat) : Option (String × Instruction) :=
  if i < count then some (addr i, decode (cmd i)) else none

theorem targets_valid (i : Nat) :
    OpenTuring.RegisterMachine.SuccessorsSatisfy (· < count) (cmd i) := by
  have bound (w s : Nat) : target w s < count := Nat.mod_lt _ (by decide)
  unfold cmd
  dsimp only
  split <;> simp [OpenTuring.RegisterMachine.SuccessorsSatisfy, bound]

-- The reference entry row has distinct positive and zero destinations.
example : decode (cmd 0) = .decNZ 8 "110" "1110" := by decide +kernel

theorem addr_zero : addr 0 = "" := by decide +kernel

end I3_276.VM.Decoder
