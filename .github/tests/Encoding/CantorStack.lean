module
import OpenTuring.Encoding.Pairing.Cantor.Stack

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring.Encoding.Pairing.Cantor

example (front back : List Nat) (tail : Nat) :
    pack (front ++ back) tail = pack front (pack back tail) := pack_append front back tail

example (values : List Nat) (tail : Nat) (positive : 0 < tail) :
    pack values tail - 1 = pack (values.map (· + 1)) (tail - 1) := pack_borrow values positive
