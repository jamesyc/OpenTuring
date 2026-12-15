module
import OpenTuring.Encoding.Postfix

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Encoding.Postfix

private def subtract (_ : Unit) (left right : Nat) : Nat := left - right
private def successor (_ : Unit) (value : Nat) : Nat := value + 1

-- A noncommutative operation detects reversal of the two stack operands.
private def word : List (Token Nat Unit Unit) := [.value 9, .value 4, .binary ()]

example : run successor subtract word [] = some [5] := rfl
example : run successor subtract [.value 4, .binary ()] [] = none := rfl
example : run successor subtract [.unary ()] [] = none := rfl

-- A successful prefix preserves an arbitrary stack suffix.
example (tail : List Nat) : run successor subtract word tail = some (5 :: tail) :=
  run_frame successor subtract word (stack := []) (output := [5]) rfl tail

-- One symbolic word can be read through the length homomorphism.
example (ops : List (Token (List Bool) Unit Unit)) (stack : List (List Bool)) :
    run (fun _ n => n) (fun _ a b => a + b)
      (ops.map (Token.map List.length)) (stack.map List.length) =
      (run (fun _ xs => xs.reverse) (fun _ xs ys => xs ++ ys) ops stack).map
        (List.map List.length) :=
  run_map List.length _ _ _ _ (fun _ _ => List.length_reverse)
    (fun _ _ _ => List.length_append) ops stack
