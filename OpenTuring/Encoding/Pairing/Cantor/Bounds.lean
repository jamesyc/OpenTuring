module

public import OpenTuring.Encoding.Pairing.Cantor

/-! Bounds for Cantor coordinates and their diagonal intervals.
These statements use the shared pairing convention; they make no monotonicity
assumption about the inverse coordinates. -/

@[expose] public section
namespace OpenTuring.Encoding.Pairing.Cantor

theorem pair_mono {a b c d : Nat} (ha : a ≤ c) (hb : b ≤ d) :
    pair a b ≤ pair c d := by
  rw [pair_as_triangle, pair_as_triangle]
  exact Nat.add_le_add (triangle_monotone (Nat.add_le_add ha hb)) hb

theorem pair_strict_right (a b : Nat) : pair a b < pair a (b + 1) := by
  have h := triangle_monotone (show a + b ≤ a + (b + 1) by omega)
  rw [pair_as_triangle, pair_as_triangle]
  omega

theorem twice_right_le (a b : Nat) : 2 * b ≤ pair a b := by
  have h := diagonalStart_lower (a + b)
  rw [diagonalStart_eq] at h
  rw [pair_as_triangle]
  omega

theorem twice_unpairRight_le (n : Nat) : 2 * unpairRight n ≤ n := by
  simpa only [unpairRight, pair_unpair] using twice_right_le (unpair n).1 (unpair n).2

theorem unpairRight_minimum (n : Nat) : pair 0 (unpairRight n) ≤ n := by
  simpa only [unpairRight, pair_unpair] using
    pair_mono (Nat.zero_le (unpair n).1) (Nat.le_refl (unpair n).2)

theorem unpairRight_le_of_le_pair_zero {n k : Nat} (h : n ≤ pair 0 k) :
    unpairRight n ≤ k := by
  apply Nat.le_of_not_gt
  intro failure
  have step : k + 1 ≤ unpairRight n := by omega
  have increasing := pair_mono (Nat.le_refl 0) step
  have minimal := unpairRight_minimum n
  have strict := pair_strict_right 0 k
  omega

/-- A whole initial segment of a diagonal is inverted by a closed formula. -/
theorem unpair_diagonal_band (a b j : Nat) (bound : j ≤ b) :
    unpair (pair (a + b) 0 + j) = (a + b - j, j) := by
  have sum : a + b - j + j = a + b := by omega
  have eq : pair (a + b - j) j = pair (a + b) 0 + j := by
    simp only [pair_as_triangle, sum, Nat.add_zero]
  rw [← eq, unpair_pair]

theorem triangle_add (a b : Nat) :
    triangle (a + b) = triangle a + triangle b + a * b := by
  induction b with
  | zero => simp [triangle]
  | succ b ih =>
    rw [Nat.add_succ, triangle_succ, ih, triangle_succ, Nat.mul_succ]
    omega

theorem pair_zero_double_gt {d : Nat} (positive : 0 < d) :
    2 * pair d 0 < pair 0 (2 * d) := by
  have h := triangle_add d d
  simp only [pair_as_triangle, Nat.add_zero, Nat.zero_add]
  rw [show 2 * d = d + d by omega, h]
  omega

private theorem triangle_ge_three_mul {n : Nat} (h : 5 ≤ n) :
    3 * n ≤ triangle n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 5 + k := ⟨n - 5, by omega⟩
  rw [triangle_add]
  change 3 * (5 + k) ≤ 15 + triangle k + 5 * k
  omega

theorem pair_zero_succ_ge_four_mul {b : Nat} (h : 5 ≤ b) :
    4 * b ≤ pair 0 (b + 1) := by
  have bound := triangle_ge_three_mul h
  simp only [pair_as_triangle, Nat.zero_add, triangle_succ]
  omega

/-- A bound on the twice-decoded tail near a diagonal's initial position. -/
theorem double_tail_bound {k x : Nat} (large : 3 ≤ k)
    (bound : x ≤ 2 * pair (k + 3 + pair 0 k) 0) :
    unpairRight (unpairRight x) ≤ pair 0 k := by
  let b := pair 0 k
  let d := k + 3 + b
  have b_large : 9 ≤ b := by
    have h := pair_mono (Nat.le_refl 0) large
    exact h
  have k_bound : 2 * k ≤ b := twice_right_le 0 k
  have d_bound : d ≤ 2 * b := by dsimp only [d]; omega
  apply Nat.le_of_not_gt
  intro failure
  have tail_bound : b + 1 ≤ unpairRight (unpairRight x) := by omega
  have first := unpairRight_minimum (unpairRight x)
  have mono := pair_mono (Nat.le_refl 0) tail_bound
  have four := pair_zero_succ_ge_four_mul (show 5 ≤ b by omega)
  have second_bound : 2 * d ≤ unpairRight x := by omega
  have second := unpairRight_minimum x
  have mono' := pair_mono (Nat.le_refl 0) second_bound
  have strict := pair_zero_double_gt (show 0 < d by dsimp only [d]; omega)
  change x ≤ 2 * pair d 0 at bound
  omega

end OpenTuring.Encoding.Pairing.Cantor
