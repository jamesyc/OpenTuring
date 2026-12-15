module
public import OpenTuring.RegisterMachine.Blocks.NativeWalk
public import OpenTuring.RegisterMachine.Blocks.Semantics

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight.Native
variable {N : Nat} [NeZero N]

/-- Native execution keeps a witness for the number of steps. -/
def execution (program : Program Reg (Fin N)) : Execution program Nat where
  run := Walk program
  refl := Walk.refl
  join := Walk.trans
  inc := Walk.inc
  zero := Walk.zero
  dec := Walk.dec
  jump := Walk.jump
  induct _ z s := Nat.rec z s

end OpenTuring.RegisterMachine.Blocks.Eight.Native
