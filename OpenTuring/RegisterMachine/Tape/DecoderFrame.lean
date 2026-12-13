module
public import OpenTuring.Machine.Tape.Symbolic
public import OpenTuring.RegisterMachine.Basic
@[expose] public section

namespace OpenTuring.RegisterMachine.DecoderFrame

open OpenTuring.Machine.Tape

/-- Checked text input reports the first invalid character or an insufficient width. -/
inductive FrameError where
  | invalidBit (position : Nat) (character : Char)
  | controlTooWide (actual width : Nat)
  deriving DecidableEq, Repr

/-- Parse only binary digits, retaining the position of the first invalid character. -/
def parseBits (text : String) : Except FrameError (List Bool) :=
  loop text.toList 0
where
  loop : List Char → Nat → Except FrameError (List Bool)
    | [], _ => .ok []
    | ch :: rest, position => do
      let bit ← if ch = '0' then .ok false else if ch = '1' then .ok true
        else .error (.invalidBit position ch)
      return bit :: (← loop rest (position + 1))

/-- A binary control word whose encoded length is bounded by its declared width. -/
structure ControlWord (width : Nat) where
  bits : List Bool
  fits : bits.length ≤ width
  deriving Repr

def ControlWord.check (bits : List Bool) (width : Nat) : Except FrameError (ControlWord width) :=
  if fits : bits.length ≤ width then .ok ⟨bits, fits⟩
  else .error (.controlTooWide bits.length width)

def ControlWord.parse (text : String) (width : Nat) : Except FrameError (ControlWord width) := do
  ControlWord.check (← parseBits text) width

/-- The tape schema is independent of register naming, order, orientation and
separator conventions. Registers may be sparse or use any caller-owned type. -/
structure Schema (Reg : Type u) where
  root : Nat
  right : Bool
  rear : List Atom
  beforeControl : List Atom
  padding : Bool
  afterControl : List Atom
  registers : List Reg
  beforeRegister : Reg → List Atom
  afterRegister : Reg → List Atom
  suffix : List Atom

/-- Assemble already encoded control cells. This lower-level operation imposes no
control-width interpretation and can also serve nonbinary control encodings. -/
def Schema.assemble (schema : Schema Reg) (control : List Atom) (rs : Reg → List Atom) : WordConfig :=
  ⟨schema.root, schema.right, schema.rear,
    schema.beforeControl ++ control ++ schema.afterControl ++
      schema.registers.flatMap (fun r => schema.beforeRegister r ++ rs r ++ schema.afterRegister r) ++
      schema.suffix⟩

/-- Construct a frame from a width-checked binary control word. -/
def Schema.frame (schema : Schema Reg) {width : Nat} (pc : ControlWord width)
    (rs : Reg → List Atom) : WordConfig :=
  schema.assemble (pc.bits.map Atom.bit ++ List.replicate (width - pc.bits.length) (.bit schema.padding)) rs

def Schema.frameBits (schema : Schema Reg) (pc : List Bool) (width : Nat)
    (rs : Reg → List Atom) : Except FrameError WordConfig := do
  return schema.frame (← ControlWord.check pc width) rs

def Schema.frameText (schema : Schema Reg) (pc : String) (width : Nat)
    (rs : Reg → List Atom) : Except FrameError WordConfig := do
  return schema.frame (← ControlWord.parse pc width) rs

abbrev Registers := Nat → List Atom

def variables : Registers := fun r => [.rep r]

/-- The concrete right-facing unary decoder protocol: contiguous register numbers,
a padding variable after the register variables, and its fixed separators. -/
structure UnaryLayout where
  root : Nat
  rear : List Bool
  count : Nat
  descending : Bool

def UnaryLayout.registers (layout : UnaryLayout) : List Nat :=
  if layout.descending then (List.range layout.count).reverse else List.range layout.count

theorem UnaryLayout.mem_registers {layout : UnaryLayout} {r : Nat} (h : r ∈ layout.registers) :
    r < layout.count := by
  unfold UnaryLayout.registers at h
  split at h <;> simpa using h

def UnaryLayout.schema (layout : UnaryLayout) : Schema Nat where
  root := layout.root
  right := true
  rear := layout.rear.map Atom.bit
  beforeControl := []
  padding := true
  afterControl := [.rep layout.count, .bit false]
  registers := layout.registers
  beforeRegister _ := [.bit false, .bit true]
  afterRegister _ := []
  suffix := List.replicate 4 (.bit false)

/-- Format a control word with a minimum width. A longer word is retained in full.
Use `schema.frame`, `schema.frameBits`, or `schema.frameText` when width is a limit. -/
def UnaryLayout.frameAtLeast (layout : UnaryLayout) (pc : List Bool) (width : Nat)
    (rs : Registers) : WordConfig :=
  layout.schema.assemble (pc.map Atom.bit ++ List.replicate (width - pc.length) (.bit true)) rs

theorem UnaryLayout.first_bit (layout : UnaryLayout) (pc : List Bool) {width : Nat} (positive : 0 < width)
    (rs : Registers) : ∃ b xs, (layout.frameAtLeast pc width rs).front = .bit b :: xs := by
  cases pc with
  | nil =>
    cases width with
    | zero => omega
    | succ width => exact ⟨true, _, rfl⟩
  | cons a xs => exact ⟨_, _, rfl⟩

/-- The padding variable follows the register variables in this concrete protocol. -/
def UnaryLayout.values (layout : UnaryLayout) (rs : Nat → α) (extra : α) (i : Nat) : α :=
  if i = layout.count then extra else rs i

variable {Address : Type v}

/-- The symbolic contracts common to the literal and interpreted decoders. -/
def Site (frame : Address → Nat → Registers → WordConfig) (width : Nat)
    (edge : WordConfig → WordConfig → Prop) (stop : WordConfig → Prop)
    (pc : Address) : Instruction Nat Address → Prop
  | .inc r dst =>
    edge (frame pc width «variables») (frame dst (width+1) (Store.set «variables» r [.bit true,.rep r]))
  | .decNZ r z nz =>
    let empty := Store.set «variables» r []
    edge (frame pc width empty) (frame z width empty) ∧
    edge (frame pc width (Store.set «variables» r [.bit true,.rep r])) (frame nz (width+1) «variables»)
  | .jmp dst => edge (frame pc width «variables») (frame dst width «variables»)
  | .halt => stop (frame pc width «variables»)

end OpenTuring.RegisterMachine.DecoderFrame
