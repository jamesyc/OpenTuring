module
import OpenTuring.RegisterMachine.Decoder.TaggedChecked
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

-- Two little-endian rows per bank: 2 path bits, a 3-bit tag, two 3-bit labels.
private def layout : Tagged.Layout := ⟨2, 3, 3⟩
private def bank (i : Nat) : Nat := if i = 1 then 0b100_000_100_01_000_001_000_11 else 0

example : layout.path (layout.entry bank 2 3) = [true, false] := by decide
example : layout.decode 3 5 (layout.entry bank 2 2) = some (.inc 0 1) := by decide
example : layout.decode 3 5 (layout.entry bank 2 3) = some (.decNZ 1 0 4) := by decide
example : layout.decode 3 5 0b101_000_100_01 = none := by decide

example : layout.encode? 1 (.decNZ (1 : Fin 3) (0 : Fin 5) 4) =
    some 0b100_000_100_01 := by decide
example : layout.encode? 4 (.inc (0 : Fin 3) (1 : Fin 5)) = none := by decide
example : (Tagged.Layout.mk 0 2 3).encode? 0 (.halt : Instruction (Fin 3) (Fin 5)) =
    none := by decide
example : (Tagged.Layout.mk 0 3 2).encode? 0 (.decNZ (1 : Fin 3) (0 : Fin 5) 4) =
    none := by decide
example : (Tagged.Layout.mk 0 1 0).encode? 0 (.halt : Instruction (Fin 0) (Fin 0)) =
    some 1 := by decide

example :
    layout.decode 3 5 0b100_000_100_01 = some (.decNZ 1 0 4) ∧
    0b100_000_100_01 % (2 ^ layout.pathBits) = 1 :=
  Tagged.Layout.decode_encode? (i := .decNZ (1 : Fin 3) (0 : Fin 5) 4) (by decide)
