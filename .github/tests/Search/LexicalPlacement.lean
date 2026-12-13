module
import OpenTuring.Compiler.LexicalPlacement

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic I3_276.Search.Compile

open OpenTuring.Compiler OpenTuring.Compiler.Lexical

private def rows : Rows Nat
  | 0 => some (.decNZ 2 3 1)
  | 1 => some .halt
  | _ => none

private def exits : Cont
  | .normal => 1
  | .escape _ => 3
  | _ => 0

example : Placed (id : Nat → Nat) rows (.op (.decNZ 2)) 0 exits := .dec rfl

example : Placed (id : Nat → Nat) rows (.op .halt) 1 exits := .halt rfl
