module

public import OpenTuring.Encoding.Pairing.Cantor.Bounds

/-! Exact synchronization of a Cantor-coded epoch cursor.
A client supplies its residual bound and the condition that a sufficiently
large first command consumes the unread tail. No inverse-coordinate monotonicity
is assumed. -/

@[expose] public section
namespace OpenTuring.Search.CantorEpochs
open OpenTuring.Encoding.Pairing.Cantor

structure Residual (remainder : Nat → Nat) : Prop where
  bounded : ∀ n, remainder n ≤ unpairRight (unpairRight n)
  exhausted : ∀ n, unpairRight (unpairRight n) + 2 ≤ unpairLeft n → remainder n = 0

def cursor (remainder : Nat → Nat) : Nat → Nat
  | 0 => 2
  | epoch + 1 => epoch + 3 + remainder (cursor remainder epoch)

namespace Residual
variable {remainder : Nat → Nat} (h : Residual remainder)
include h

/-- A useful coarse bound, without assuming that the cursor is monotone. -/
theorem cursor_bounds (epoch : Nat) :
    epoch + 2 ≤ cursor remainder epoch ∧ cursor remainder epoch ≤ 2 * (epoch + 2) := by
  induction epoch with
  | zero => change 2 ≤ 2 ∧ 2 ≤ 4; decide
  | succ epoch ih =>
    have hr := h.bounded (cursor remainder epoch)
    have h₁ := twice_unpairRight_le (cursor remainder epoch)
    have h₂ := twice_unpairRight_le (unpairRight (cursor remainder epoch))
    rw [cursor]
    omega

theorem exhausted_band {k j : Nat} (bound : j ≤ pair 0 k) :
    remainder (pair (k + 3 + pair 0 k) 0 + j) = 0 := by
  apply h.exhausted
  have coordinates := unpair_diagonal_band (k + 3) (pair 0 k) j bound
  have second : unpairRight (pair (k + 3 + pair 0 k) 0 + j) = j :=
    congrArg Prod.snd coordinates
  have first : unpairLeft (pair (k + 3 + pair 0 k) 0 + j) =
      k + 3 + pair 0 k - j := congrArg Prod.fst coordinates
  rw [second, first]
  have inner := unpairRight_le_of_le_pair_zero bound
  omega

/-- The cursor reaches the exact code used to prefix any prescribed command word. -/
theorem synchronize {k : Nat} (large : 3 ≤ k) :
    cursor remainder (pair (k + 3) (pair 0 k) - 2) = pair (k + 3) (pair 0 k) := by
  let b := pair 0 k
  let m := pair (k + 3 + b) 0
  have b_large : 9 ≤ b := pair_mono (Nat.le_refl 0) large
  have m_large : 3 ≤ m := by
    have hm := left_le (k + 3 + b) 0
    dsimp only [m]
    omega
  have last := (h.cursor_bounds (m - 3)).2
  have double : cursor remainder (m - 3) ≤ 2 * m := by omega
  have residual := h.bounded (cursor remainder (m - 3))
  have tail := double_tail_bound large double
  have in_band : m ≤ cursor remainder (m - 2) ∧ cursor remainder (m - 2) ≤ m + b := by
    rw [show m - 2 = (m - 3) + 1 by omega, cursor]
    omega
  have band_zero : ∀ x, m ≤ x → x ≤ m + b → remainder x = 0 := by
    intro x lower upper
    have eq : x = m + (x - m) := by omega
    rw [eq]
    exact h.exhausted_band (by omega)
  have zero := band_zero _ in_band.1 in_band.2
  have first : cursor remainder (m - 1) = m + 1 := by
    rw [show m - 1 = (m - 2) + 1 by omega, cursor, zero]
    omega
  have traverse : ∀ j, j + 1 ≤ b → cursor remainder (m + j - 1) = m + j + 1 := by
    intro j
    induction j with
    | zero => intro _; simpa only [Nat.add_zero] using first
    | succ j ih =>
      intro limit
      have previous := ih (by omega)
      have done := band_zero (m + j + 1) (by omega) (by omega)
      rw [show m + (j + 1) - 1 = (m + j - 1) + 1 by omega, cursor, previous, done]
      omega
  have finish := traverse (b - 1) (by omega)
  have code : pair (k + 3) b = m + b := by
    simp only [m, pair_as_triangle, Nat.add_zero]
  change cursor remainder (pair (k + 3) b - 2) = pair (k + 3) b
  rw [code]
  have index : m + (b - 1) - 1 = m + b - 2 := by omega
  have value : m + (b - 1) + 1 = m + b := by omega
  rwa [index, value] at finish

end Residual
end OpenTuring.Search.CantorEpochs
