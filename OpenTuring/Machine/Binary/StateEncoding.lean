module

public import Init.Data.List.FinRange

@[expose] public section
namespace OpenTuring.Machine.Binary

/-- The enumeration fixes the order of rows in generated formulas. The numbering
fixes their numeral labels, which may be sparse and need not follow that order. -/
structure StateEncoding (Q : Type v) where
  states : List Q
  covers : ∀ q, q ∈ states
  code : Q → Nat
  injective : ∀ ⦃a b⦄, code a = code b → a = b

/-- Enumerate finite state numbers in increasing order, preserving their values. -/
def StateEncoding.fin (n : Nat) : StateEncoding (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, Fin.val, fun _ _ h => Fin.ext h⟩

end OpenTuring.Machine.Binary
