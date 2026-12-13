module

public import OpenTuring.Machine.Checkpoints
public import OpenTuring.RegisterMachine.Basic

/-! A finite register file can be compared without deciding equality of
functions. This comparator can be used to check register checkpoints. -/

@[expose] public section

namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v} [DecidableEq Label]

/-- Compare the program counter and every register in an explicit enumeration. -/
def State.checkEqOn (registers : List Reg) (x y : State Reg Label) : Bool :=
  decide (x.pc = y.pc) && registers.all fun r => x.regs r == y.regs r

theorem State.checkEqOn_sound {registers : List Reg} (cover : ∀ r, r ∈ registers)
    (x y : State Reg Label) (equal : x.checkEqOn registers y = true) : x = y := by
  rcases x with ⟨p, xs⟩
  rcases y with ⟨q, ys⟩
  simp only [State.checkEqOn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at equal
  cases equal.1
  cases funext (fun r => equal.2 r (cover r))
  rfl

def State.checkEq {R : Nat} (x y : State (Fin R) Label) : Bool :=
  x.checkEqOn (List.finRange R) y

theorem State.checkEq_sound {R : Nat} (x y : State (Fin R) Label)
    (equal : x.checkEq y = true) : x = y :=
  State.checkEqOn_sound List.mem_finRange x y equal

end OpenTuring.RegisterMachine
