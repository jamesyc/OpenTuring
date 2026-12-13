module
import OpenTuring.Compiler.PrefixTree.Properties

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Compiler.SelectorTree

open OpenTuring.Compiler.Source

private def words : List (List Nat × Nat) :=
  [([2, 8], 10), ([1], 11), ([2], 12), ([], 13), ([2, 9], 14), ([1], 15)]

example : PrefixTree.groups words =
    [(2, [([8], 10), ([], 12), ([9], 14)]), (1, [([], 11), ([], 15)])] := rfl

example : PrefixTree.build (Key := Nat) 0 [([], 13)] = .exhausted := rfl

example : PrefixTree.build (Key := Nat) 1 [([], 13)] = .leaf [13] := rfl

example : PrefixTree.build (Key := Nat) (Label := Nat) 1 [] = .leaf [] := rfl

example : PrefixTree.build 3 words = .fork [13]
    [(2, .fork [12] [(8, .leaf [10]), (9, .leaf [14])]), (1, .leaf [11, 15])] := rfl

example : (PrefixTree.build (Key := Nat) 1 [([], 13), ([2], 14)]).fold
    [100] id (fun labels arms => labels ++ arms.flatMap Prod.snd) = [13, 100] := rfl

example (word : List Nat) :
    (PrefixTree.build (PrefixTree.sufficientFuel words) words).lookup word =
      PrefixTree.labelsAt words word :=
  PrefixTree.lookup_build_sufficient words word

example : (PrefixTree.build (PrefixTree.sufficientFuel words) words).lookup [1] = [11, 15] := rfl
example : (PrefixTree.build (PrefixTree.sufficientFuel words) words).lookup [2] = [12] := rfl
