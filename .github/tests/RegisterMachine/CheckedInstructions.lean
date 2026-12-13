module
import OpenTuring.RegisterMachine.Decoder.Tagged
import OpenTuring.RegisterMachine.Blocks.Patterns

open OpenTuring.RegisterMachine

-- Zero and positive destinations are distinct, and both must fit.
example : Tagged.instruction? 3 5 4 0 4 = some (.decNZ 1 0 4) := by decide
example : Tagged.instruction? 3 5 4 5 4 = none := by decide
example : Tagged.instruction? 3 5 4 0 5 = none := by decide
example : Tagged.instruction? 3 5 6 1 1 = none := by decide
example : Tagged.instruction? 3 5 7 0 0 = some .halt := by decide
example : Tagged.instruction? 3 5 8 0 0 = none := by decide

-- An out-of-range address must fail even when the default index matches.
private def loop : Program Blocks.Eight.Reg (Fin 2) := fun _ => .jmp 0

example : Blocks.Eight.jumpAt loop 1 0 := by decide
example : ¬ Blocks.Eight.jumpAt loop 2 0 := by decide
example : ¬ Blocks.Eight.jumpAt loop 1 2 := by decide
