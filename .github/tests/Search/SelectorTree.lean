module
import OpenTuring.Compiler.SelectorTree

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Calculus.RelationEquations.Guarded.Signature

namespace SelectorTreeConsumer

open OpenTuring.Compiler.Source

private def readDigit (stream : List Nat) : List Nat × List Nat :=
  ([stream.headD 0], stream.tail)

private def matchesIndex (value : List Nat) (index : Nat) : Bool :=
  decide (value.headD 0 = index)

private def branching {Label : Type} (first second last : Label) : SelectorTree Label :=
  .branch .stream [.leaf first, .branch .dictionarySuffix [.leaf second, .leaf last]]

-- The dictionary fork inspects its own value and preserves the stream.
example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [7]) 3 [1, 42] =
      .ok (c, [42]) := rfl

-- The same last arm accepts values above the second stream index.
example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [0]) 3 [12, 42] =
      .ok (b, [42]) := rfl

example {Label : Type} (a b c : Label) :
    (branching a b c).run readDigit matchesIndex (fun () => [0]) 2 [1, 42] = .error .fuelExhausted := rfl

example : (SelectorTree.arms false [] : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [0, 42] = .error .emptyArms := rfl

example : (SelectorTree.fail : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [] = .error .rejected := rfl

example : (SelectorTree.fail : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 0 [] = .error .fuelExhausted := rfl
example : (SelectorTree.fail : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [] = .error .rejected := rfl
example : (SelectorTree.arms false [] : SelectorTree Unit).run readDigit matchesIndex
    (fun () => []) 3 [] = .error .emptyArms := rfl

end SelectorTreeConsumer
