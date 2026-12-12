module
public import Turing.RegisterMachine.Blocks.Eight

@[expose] public section
namespace Turing.RegisterMachine.Blocks.Eight
variable {N : Nat} [NeZero N] (program : Program Reg (Fin N))

/-- A total index for state expressions. Each instruction check below
requires the source and every successor to be in range before indexing. -/
def index (i : Nat) : Fin N := if h : i < N then ⟨i,h⟩ else 0

abbrev incAt (i : Nat) (r : Reg) (j : Nat) :=
  i < N ∧ j < N ∧ program (index i) = .inc r (index j)
abbrev decAt (i : Nat) (r : Reg) (pos z : Nat) :=
  i < N ∧ pos < N ∧ z < N ∧ program (index i) = .decNZ r (index z) (index pos)
abbrev jumpAt (i j : Nat) :=
  i < N ∧ j < N ∧ program (index i) = .jmp (index j)

abbrev PairBlock (i : Nat) (r : Reg) :=
  incAt program i 2 (i+1) ∧ decAt program (i+1) 7 (i+2) (i+3) ∧ incAt program (i+2) r i ∧
  decAt program (i+3) 2 (i+4) (i+5) ∧ incAt program (i+4) 7 (i+3) ∧ decAt program (i+5) 7 (i+1) (i+6)

abbrev UnpairBlock (i : Nat) (r : Reg) :=
  decAt program i r (i+1) (i+6) ∧ decAt program (i+1) 7 (i+2) (i+3) ∧ incAt program (i+2) 1 i ∧
  decAt program (i+3) 1 (i+4) (i+5) ∧ incAt program (i+4) 7 (i+3) ∧ incAt program (i+5) 7 i ∧
  decAt program (i+6) 1 (i+7) (i+8) ∧ incAt program (i+7) r (i+6)

abbrev MoveBlock (i : Nat) (r s : Reg) :=
  decAt program i r (i+1) (i+2) ∧ incAt program (i+1) s i

abbrev CopyBlock (i : Nat) (r : Reg) :=
  decAt program i r (i+1) (i+3) ∧ incAt program (i+1) 2 (i+2) ∧ incAt program (i+2) 7 i ∧ MoveBlock program (i+3) 7 r

abbrev PushBlock (i : Nat) := MoveBlock program i 0 7 ∧ PairBlock program (i+2) 0

abbrev ImpBlock (i : Nat) :=
  UnpairBlock program i 0 ∧ PairBlock program (i+8) 1 ∧ incAt program (i+14) 2 (i+15) ∧
  incAt program (i+15) 2 (i+16) ∧ incAt program (i+16) 2 (i+17) ∧ incAt program (i+17) 2 (i+18) ∧
  decAt program (i+18) 1 (i+14) (i+19)

abbrev ReadBlock (i : Nat) (r : Reg) := UnpairBlock program i 3 ∧ MoveBlock program (i+8) 7 r

abbrev Compare (i dead diff : Nat) :=
  jumpAt program i (i+3) ∧ decAt program (i+1) 7 (i+3) (i+4) ∧ decAt program (i+2) 7 (i+4) (i+8) ∧
  decAt program (i+3) 6 (i+1) (i+2) ∧ jumpAt program (i+4) (i+5) ∧ decAt program (i+5) 7 (i+5) (i+6) ∧
  decAt program (i+6) 6 (i+6) (i+7) ∧ decAt program (i+7) 6 dead diff

set_option synthInstance.maxSize 1024 in
instance (i : Nat) : Decidable (ImpBlock program i) := by
  unfold ImpBlock
  infer_instance

end Turing.RegisterMachine.Blocks.Eight
