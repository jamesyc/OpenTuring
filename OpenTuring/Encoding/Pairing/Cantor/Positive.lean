module

public import OpenTuring.Encoding.Pairing.Cantor

/-! Enumerating pairs of positive codes without reserving a dummy index. -/
@[expose] public section
namespace OpenTuring.Encoding.Pairing.Cantor

def positivePair (n : Nat) : {x : Nat // 0 < x} × {y : Nat // 0 < y} :=
  (⟨(unpair n).1 + 1, Nat.succ_pos _⟩, ⟨(unpair n).2 + 1, Nat.succ_pos _⟩)

theorem positivePair_covers (x y : {a : Nat // 0 < a}) :
    ∃ n, positivePair n = (x, y) := by
  refine ⟨pair (x.val - 1) (y.val - 1), ?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> simp only [positivePair, unpair_pair]
  · exact Nat.sub_add_cancel x.property
  · exact Nat.sub_add_cancel y.property

end OpenTuring.Encoding.Pairing.Cantor
