module
public import OpenTuring.Machine.PartialRun
public import OpenTuring.Store

/-! Minsky programs with an arbitrary type of register names and control labels.
Finite tables specialize both types to `Fin`; a symbolic program can use an
inductive type for either. A missing successor denotes a halt. -/
@[expose] public section

namespace OpenTuring.RegisterMachine

universe u v w z

inductive Instruction (Reg : Type u) (Label : Type v) where
  | inc (reg : Reg) (next : Label)
  | decNZ (reg : Reg) (zeroTarget positiveTarget : Label)
  | jmp (next : Label)
  | halt
  deriving DecidableEq, Repr

/-- Map register and control names without requiring a bijection. -/
def Instruction.map {R : Type u} {S : Type v} {Q : Type w} {L : Type z}
    (register : R → S) (label : Q → L) : Instruction R Q → Instruction S L
  | .inc r q => .inc (register r) (label q)
  | .decNZ r zero positive => .decNZ (register r) (label zero) (label positive)
  | .jmp q => .jmp (label q)
  | .halt => .halt

abbrev Program (Reg : Type u) (Label : Type v) := Label → Instruction Reg Label

structure State (Reg : Type u) (Label : Type v) where
  pc : Label
  regs : Reg → Nat

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]

def step (program : Program Reg Label) (s : State Reg Label) : Option (State Reg Label) :=
  match program s.pc with
  | .inc r next => some ⟨next, Store.set s.regs r (s.regs r + 1)⟩
  | .decNZ r zero positive =>
    match s.regs r with
    | 0 => some ⟨zero, s.regs⟩
    | n + 1 => some ⟨positive, Store.set s.regs r n⟩
  | .jmp next => some ⟨next, s.regs⟩
  | .halt => none


end OpenTuring.RegisterMachine
