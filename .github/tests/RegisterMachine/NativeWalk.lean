module
import OpenTuring.RegisterMachine.Blocks.NativeWalk

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.RegisterMachine.Blocks.Semantics

open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight

private def program : Program Reg (Fin 2) :=
  fun pc => if pc = 0 then .inc 0 1 else .jmp 1

-- Compose an actual increment with a jump without importing model arithmetic.
example (s : Bank Nat) : Native.Walk program 0 s 1 (s.put 0 (s.get 0 + 1)) :=
  (Native.Walk.inc (show incAt program 0 0 1 from by decide) s).trans
    (Native.Walk.jump (show jumpAt program 1 1 from by decide) _)
