module
public import I3_276.Search.Program
public import OpenTuring.RegisterMachine.Basic
@[expose] public section

namespace I3_276.Search

structure Code where
  entry : Nat
  size : Nat
  row : Nat → Option (OpenTuring.RegisterMachine.Instruction Nat Nat)
  deriving Inhabited

/-- The scheduler uses the native register state in its own register numbering. -/
abbrev State := OpenTuring.RegisterMachine.State Nat Nat

def State.write (s : State) (next r value : Nat) : State :=
  ⟨next, OpenTuring.Store.set s.regs r value⟩

/-- A missing encoded row ends the run. A present row executes as a native instruction. -/
def sourceStep (c : Code) (s : State) : Option State := do
  let row ← c.row s.pc
  OpenTuring.RegisterMachine.step (fun _ => row) s

theorem sourceStep_eq (c : Code) (s : State) :
    sourceStep c s = (do
      match ← c.row s.pc with
      | .inc r dst => some (s.write dst r (s.regs r + 1))
      | .decNZ r zeroTarget positive =>
        if s.regs r = 0 then some {s with pc := zeroTarget}
        else some (s.write positive r (s.regs r - 1))
      | .jmp dst => some {s with pc := dst}
      | .halt => none) := by
  unfold sourceStep
  cases row : c.row s.pc with
  | none => rfl
  | some op =>
    cases op with
    | inc | jmp | halt => rfl
    | decNZ r zeroTarget positive =>
      cases value : s.regs r <;>
        simp [Bind.bind, Option.bind, OpenTuring.RegisterMachine.step, value, State.write]

end I3_276.Search
