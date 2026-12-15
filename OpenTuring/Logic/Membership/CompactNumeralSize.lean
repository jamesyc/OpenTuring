module
public import OpenTuring.Logic.Membership.CompactNumeral
public import OpenTuring.Logic.FormulaSize

/-! Exact constructor counts, not sizes of serialized indices or evaluation costs. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Logic.Membership.Formula (nodes)

/-- Count one bits among the `k` least significant bits of `n`. -/
def lowOnes : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => lowOnes k (n / 2) + n % 2

theorem lowOnes_le (k n : Nat) : lowOnes k n ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [lowOnes]
    have := ih (n / 2)
    omega

/-- The guard adds eleven constructors per bit. A set bit also appends
one copy of the edge, one existential and one conjunction. -/
theorem nodes_powerBits {edge : BinaryBuilder} {cost : Nat}
    (he : ∀ a b d, nodes (edge a b d) = cost) (k n a b d : Nat) :
    nodes (powerBits edge k n a b d) = cost + 11 * k + (cost + 2) * lowOnes k n := by
  induction k generalizing n a b d with
  | zero => simp only [powerBits, he, lowOnes, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [powerBits, lowOnes, Nat.mul_add (cost + 2)]
    split
    · rename_i h
      simp only [guardedDouble, someSet, every, implies, either, both, eq, nodes, ih, h,
        Nat.mul_zero]
      omega
    · rename_i h
      simp only [appendEdge, guardedDouble, someSet, every, implies, either, both, eq, nodes,
        ih, he, show n % 2 = 1 by omega, Nat.mul_one]
      omega

/-- A positive numeral costs 18 nodes for the empty witness and first
successor, 11 per remaining bit and 14 more for each remaining one. -/
theorem nodes_compactNumeral (n a d : Nat) :
    nodes (compactNumeral n a d) =
      if n = 0 then 4 else 18 + 11 * n.log2 + 14 * lowOnes n.log2 n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · have hs : ∀ a b d, nodes (successor a b d) = 12 := fun _ _ _ => rfl
    simp only [compactNumeral, compactPower, ite_eq_right hn, someSet, both,
      nodes, nodes_powerBits hs, show nodes (empty d (d + 1)) = 4 by rfl]
    omega

theorem nodes_compactNumeral_le (n a d : Nat) :
    nodes (compactNumeral n a d) ≤ 18 + 25 * n.log2 := by
  rw [nodes_compactNumeral]
  have := lowOnes_le n.log2 n
  split <;> omega

/-- Even at small inputs the guarded compiler never costs more than the
unary builder. Equality occurs at zero and one. -/
theorem nodes_compactNumeral_le_numeral (n a d : Nat) :
    nodes (compactNumeral n a d) ≤ nodes (numeral n a d) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => exact Nat.le_refl _
    | 2 => exact (by decide : 29 ≤ 32)
    | n + 3 =>
      have h := ih ((n + 3) / 2) (by omega)
      rw [nodes_compactNumeral, nodes_numeral, ite_eq_right (by omega)] at h
      rw [nodes_compactNumeral, nodes_numeral, ite_eq_right (by omega),
        Nat.log2_def (n + 3), ite_eq_left (by omega), lowOnes]
      omega

end OpenTuring.Logic.Membership.UncheckedSetFormula
