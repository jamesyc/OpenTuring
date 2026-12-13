module

public import Std

/-! Prefix words for arbitrary arity-tagged tokens. -/

@[expose] public section

namespace OpenTuring.Encoding.Words

structure Token where
  arity : Nat
  tag : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Compare exactly the requested number of tokens and return both unconsumed
suffixes. A mismatch or exhaustion before that count fails. -/
def comparePrefix : Nat → List Token → List Token → Option (List Token × List Token)
  | 0, left, right => some (left, right)
  | n + 1, a :: left, b :: right => if a = b then comparePrefix n left right else none
  | _ + 1, _, _ => none

theorem comparePrefix_append (common left right : List Token) :
    comparePrefix common.length (common ++ left) (common ++ right) = some (left, right) := by
  induction common with
  | nil => rfl
  | cons tok tokens ih => simpa [comparePrefix] using ih

end OpenTuring.Encoding.Words
