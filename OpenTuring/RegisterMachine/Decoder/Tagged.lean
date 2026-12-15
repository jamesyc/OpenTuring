module
public import OpenTuring.RegisterMachine.Basic

@[expose] public section
namespace OpenTuring.RegisterMachine.Tagged
/-- A finite register instruction with two successor slots. The first
block of tags increments, the second decrements (zero branch first),
then come jump and halt. Unused slots must be zero. -/
def instruction? (registers labels op a b : Nat) :
    Option (Instruction (Fin registers) (Fin labels)) :=
  if inc : op < registers then
    if valid : a < labels ∧ b = 0 then some (.inc ⟨op,inc⟩ ⟨a,valid.1⟩) else none
  else if dec : op - registers < registers then
    if valid : a < labels ∧ b < labels then
      some (.decNZ ⟨op-registers,dec⟩ ⟨a,valid.1⟩ ⟨b,valid.2⟩)
    else none
  else if op = 2 * registers then
    if valid : a < labels ∧ b = 0 then some (.jmp ⟨a,valid.1⟩) else none
  else if op = 2 * registers + 1 ∧ a = 0 ∧ b = 0 then some .halt
  else none

/-- Optional low-bit-first row format: path, tag, then two equal-width labels.
The bank function and the number of rows packed into each bank are client data. -/
structure Layout where
  pathBits : Nat
  tagBits : Nat
  labelBits : Nat

def Layout.entry (l : Layout) (bank : Nat → Nat) (rows : Nat) [NeZero rows] (i : Nat) : Nat :=
  bank (i / rows) >>> ((l.pathBits + l.tagBits + 2 * l.labelBits) * (i % rows))

def Layout.path (l : Layout) (word : Nat) : List Bool :=
  (List.range l.pathBits).map fun i => word.testBit i

def Layout.decode (l : Layout) (registers labels word : Nat) :
    Option (Instruction (Fin registers) (Fin labels)) :=
  instruction? registers labels ((word >>> l.pathBits) % (2 ^ l.tagBits))
    ((word >>> (l.pathBits + l.tagBits)) % (2 ^ l.labelBits))
    ((word >>> (l.pathBits + l.tagBits + l.labelBits)) % (2 ^ l.labelBits))

variable {R Q : Type}

/-- A checked image has a total program without a fallback instruction. -/
def program (image : Q → Option (Instruction R Q)) (valid : ∀ q, (image q).isSome) :
    Program R Q := fun q => (image q).get (valid q)

theorem instruction_eq (image : Q → Option (Instruction R Q)) (valid : ∀ q, (image q).isSome)
    (q : Q) : image q = some (program image valid q) := (Option.some_get (valid q)).symm

end OpenTuring.RegisterMachine.Tagged
