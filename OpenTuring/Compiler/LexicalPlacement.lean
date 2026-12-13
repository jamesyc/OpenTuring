module

public import OpenTuring.Compiler.Program
public import OpenTuring.RegisterMachine.Basic

@[expose] public section

namespace OpenTuring.Compiler.Lexical

/-- A program boundary that exposes only its optional native instruction rows. -/
abbrev Rows (Reg : Type u) := Nat → Option (OpenTuring.RegisterMachine.Instruction Reg Nat)

abbrev Cont := Flow → Nat

def left (k : Cont) (rightPC : Nat) : Cont := fun f =>
  (f.fromLeft.map k).getD rightPC

def right (k : Cont) (entry : Nat) : Cont := fun f =>
  (f.fromRight.map k).getD entry

/-- A lexical break or continue occupies no flat instruction. A pair of
nested blocks shares the same entry and may have a backward edge. -/
inductive Placed {Reg : Type u} {Target : Type v} [DecidableEq Reg] (allocate : Reg → Target)
    (rows : Rows Target) : Program Reg → Nat → Cont → Prop
  | inc : rows i = some (.inc (allocate r) (k .normal)) → Placed allocate rows (.op (.inc r)) i k
  | dec : rows i = some (.decNZ (allocate r) (k (.escape 0)) (k .normal)) → Placed allocate rows (.op (.decNZ r)) i k
  | escape : i = k ((Op.break_ n : Op Reg).effect (fun _ => (0 : Nat))).1 → Placed allocate rows (.op (.break_ n)) i k
  | repeatAt : i = k (.repeatAt n) → Placed allocate rows (.op (.continue_ n)) i k
  | halt : rows i = some .halt → Placed allocate rows (.op .halt) i k
  | seq : Placed allocate rows p i (left k j) → Placed allocate rows q j (right k i) → Placed allocate rows (.seq p q) i k

end OpenTuring.Compiler.Lexical
