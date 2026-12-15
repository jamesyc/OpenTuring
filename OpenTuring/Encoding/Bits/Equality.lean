module

public import OpenTuring.Encoding.Bits

/-! Equality of packed binary words determines every blank-extended cell.
Trailing zeros do not need to be retained by the finite list representation.+-/

@[expose] public section
namespace OpenTuring.Encoding.Bits

theorem getD_eq_of_bits_eq {left right : List Bool} (same : bits left = bits right)
    (index : Nat) : left.getD index false = right.getD index false := by
  induction index generalizing left right with
  | zero =>
    have first : (if left.headD false then 1 else 0) =
        (if right.headD false then 1 else 0) := by
      rw [← bits_mod_two, ← bits_mod_two, same]
    have heads : left.headD false = right.headD false := by
      cases l : left.headD false <;> cases r : right.headD false <;>
        simp only [l, r, Bool.false_eq_true, ↓reduceIte] at first ⊢ <;> omega
    cases left <;> cases right <;> exact heads
  | succ index induction =>
    have tails : bits left.tail = bits right.tail := by
      rw [← bits_div_two, ← bits_div_two, same]
    have cells := induction tails
    cases left <;> cases right <;> exact cells

end OpenTuring.Encoding.Bits
