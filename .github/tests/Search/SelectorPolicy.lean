module
import OpenTuring.Compiler.SelectorPolicy

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Calculus.RelationEquations.Guarded.Signature

open OpenTuring.Compiler.Source

private def words : List (List Nat × Nat) := [([7], 17), ([3], 13)]
private def trie := PrefixTree.build (PrefixTree.sufficientFuel words) words

example : (SelectorPolicy.forPair 7 3).project trie = .arms true [.leaf 17, .leaf 13] := rfl

example : (SelectorPolicy.stream : SelectorPolicy Nat).project trie =
    .arms false [.leaf 17, .leaf 13] := rfl

example :
    ((SelectorPolicy.forPair 7 3).project trie).run
      (fun (_ : Nat) => (0, 1)) (fun x i => x == i) (fun () => 1) 2 42 = .ok (13, 42) := rfl

-- A complete word may also be a prefix; both labels remain selectable.
private def mixed : List (List Nat × Nat) := [([], 10), ([7], 17)]
example : (SelectorPolicy.stream : SelectorPolicy Nat).project
    (PrefixTree.build (PrefixTree.sufficientFuel mixed) mixed) =
    .arms false [.leaf 10, .leaf 17] := rfl

-- Duplicate terminal paths preserve all labels in their original order.
private def duplicates : List (List Nat × Nat) := [([7], 17), ([7], 27)]
example : (SelectorPolicy.stream : SelectorPolicy Nat).project
    (PrefixTree.build (PrefixTree.sufficientFuel duplicates) duplicates) =
    .arms false [.leaf 17, .leaf 27] := rfl

-- A mixed node uses a stream choice even if its token pair has a dictionary policy.
private def mixedPair : List (List Nat × Nat) := [([], 10), ([7], 17), ([3], 13)]
example : (SelectorPolicy.forPair 7 3).project
    (PrefixTree.build (PrefixTree.sufficientFuel mixedPair) mixedPair) =
    .arms false [.leaf 10, .leaf 17, .leaf 13] := rfl

example : ((SelectorPolicy.stream : SelectorPolicy Nat).project
    (PrefixTree.build (PrefixTree.sufficientFuel mixed) mixed)).run
    (fun (n : Nat) => (n, 0)) (fun n i => n == i) (fun () => 0) 2 0 = .ok (10, 0) := rfl
example : ((SelectorPolicy.stream : SelectorPolicy Nat).project
    (PrefixTree.build (PrefixTree.sufficientFuel mixed) mixed)).run
    (fun (n : Nat) => (n, 0)) (fun n i => n == i) (fun () => 0) 2 1 = .ok (17, 0) := rfl
