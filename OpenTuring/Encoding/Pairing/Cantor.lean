module
public import Std

/-! Cantor's diagonal enumeration, with the second coordinate increasing along
each diagonal. The inverse locates its diagonal by binary search. -/
@[expose] public section

namespace OpenTuring.Encoding.Pairing.Cantor

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

@[simp] theorem triangle_zero : triangle 0 = 0 := rfl

theorem triangle_succ (n : Nat) : triangle (n + 1) = triangle n + n + 1 := by
  simp only [triangle, Nat.add_assoc]

theorem triangle_twice (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Nat.mul_add] at ih
      simp only [triangle, Nat.mul_add, Nat.succ_mul, Nat.mul_succ]
      omega

theorem triangle_monotone {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

theorem pair_as_triangle (a b : Nat) : pair a b = triangle (a + b) + b := by
  unfold pair
  rw [← triangle_twice, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem right_le (a b : Nat) : b ≤ pair a b := by
  rw [pair_as_triangle]
  exact Nat.le_add_left ..

theorem positive_left {a : Nat} (h : 0 < a) (b : Nat) : 0 < pair a b := by
  have h₁ : triangle 1 ≤ triangle (a + b) := triangle_monotone (by omega)
  change 1 ≤ triangle (a + b) at h₁
  rw [pair_as_triangle]
  omega

private theorem lt_next (a b : Nat) : pair a b < triangle (a + b + 1) := by
  simp only [pair_as_triangle, triangle]
  omega

theorem pair_eq {a b x y : Nat} (h : pair a b = pair x y) : a = x ∧ b = y := by
  have noSmaller {a b x y : Nat} (h : pair a b = pair x y) : ¬ a + b < x + y := by
    intro hab
    have h₁ := Nat.lt_of_lt_of_le (lt_next a b) (triangle_monotone hab)
    have h₂ : triangle (x + y) ≤ pair x y := by
      rw [pair_as_triangle]
      exact Nat.le_add_right ..
    exact (Nat.not_lt_of_ge h₂) (h ▸ h₁)
  have sums : a + b = x + y :=
    Nat.le_antisymm (Nat.le_of_not_gt (noSmaller h.symm)) (Nat.le_of_not_gt (noSmaller h))
  rw [pair_as_triangle, pair_as_triangle, sums] at h
  have right : b = y := Nat.add_left_cancel h
  exact ⟨Nat.add_right_cancel (by simpa only [right] using sums), right⟩


/-- Closed triangular number used by the executable decoder. -/
def diagonalStart (n : Nat) : Nat := n * (n + 1) / 2

theorem diagonalStart_eq (n : Nat) : diagonalStart n = triangle n := by
  unfold diagonalStart
  rw [← triangle_twice, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem diagonalStart_succ (n : Nat) :
    diagonalStart (n + 1) = diagonalStart n + (n + 1) := by
  rw [diagonalStart_eq, diagonalStart_eq, triangle]

theorem diagonalStart_lower (n : Nat) : n ≤ diagonalStart n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [diagonalStart_succ]
    exact Nat.le_add_left _ _

/-- Binary search for the diagonal containing the code. The interval
width is a fuel bound, while balanced splitting gives logarithmic depth. -/
def locate (code : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if diagonalStart mid ≤ code then locate code fuel mid hi
      else locate code fuel lo (mid - 1)

theorem locate_spec (code fuel lo hi : Nat) (hOrder : lo ≤ hi)
    (hLower : diagonalStart lo ≤ code) (hUpper : code < diagonalStart (hi + 1))
    (hFuel : hi - lo ≤ fuel) :
    diagonalStart (locate code fuel lo hi) ≤ code ∧
      code < diagonalStart (locate code fuel lo hi + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have heq : hi = lo := by omega
    subst hi
    exact ⟨hLower, hUpper⟩
  | succ fuel ih =>
    by_cases heq : hi ≤ lo
    · have hh : hi = lo := by omega
      subst hi
      simpa only [locate, Nat.le_refl, ↓reduceIte] using And.intro hLower hUpper
    · let mid := (lo + hi + 1) / 2
      have hlt : lo < mid := by dsimp only [mid]; omega
      have hle : mid ≤ hi := by dsimp only [mid]; omega
      by_cases hmid : diagonalStart mid ≤ code
      · have hr := ih mid hi hle hmid hUpper (by omega)
        simpa only [locate, heq, ↓reduceIte, show diagonalStart ((lo + hi + 1) / 2) ≤ code from hmid] using hr
      · have hBound : code < diagonalStart (mid - 1 + 1) := by
          have hNat : mid - 1 + 1 = mid := by omega
          rw [hNat]
          omega
        have hr := ih lo (mid - 1) (by omega) hLower hBound (by omega)
        simpa only [locate, heq, ↓reduceIte,
          show ¬diagonalStart ((lo + hi + 1) / 2) ≤ code from hmid] using hr

def unpair (n : Nat) : Nat × Nat :=
  let sum := locate n n 0 n
  let second := n - diagonalStart sum
  (sum - second, second)

/-- First coordinate of a decoded Cantor pair. -/
def unpairLeft (n : Nat) : Nat := (unpair n).1

/-- Second coordinate of a decoded Cantor pair. -/
def unpairRight (n : Nat) : Nat := (unpair n).2

@[simp] theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  let sum := locate n n 0 n
  let base := diagonalStart sum
  let y := n - base
  have hs := locate_spec n n 0 n (Nat.zero_le _) (by change 0 ≤ n; omega)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (diagonalStart_lower (n + 1))) (by omega)
  change base ≤ n ∧ n < diagonalStart (sum + 1) at hs
  have hUpper := hs.2
  rw [diagonalStart_succ] at hUpper
  have hSum : sum - y + y = sum := by dsimp only [base, y] at *; omega
  change pair (sum - y) y = n
  rw [pair_as_triangle, hSum, ← diagonalStart_eq]
  dsimp only [base, y] at *
  omega

@[simp] theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  have h := pair_eq (pair_unpair (pair a b))
  exact Prod.ext h.1 h.2

@[simp] theorem unpairLeft_pair (a b : Nat) : unpairLeft (pair a b) = a :=
  congrArg Prod.fst (unpair_pair a b)

@[simp] theorem unpairRight_pair (a b : Nat) : unpairRight (pair a b) = b :=
  congrArg Prod.snd (unpair_pair a b)

theorem right_lt_of_left_pos {a : Nat} (h : 0 < a) (b : Nat) : b < pair a b := by
  have ht := diagonalStart_lower (a + b)
  rw [diagonalStart_eq] at ht
  rw [pair_as_triangle]
  omega

/-- One iteration of the release's two-register unpair loop. -/
def advance (p : Nat × Nat) : Nat × Nat :=
  if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)

theorem pair_advance (p : Nat × Nat) :
    pair (advance p).1 (advance p).2 = pair p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    simp only [advance, ↓reduceIte, pair_as_triangle, Nat.add_zero, Nat.zero_add, triangle]
    omega
  | succ a =>
    simp only [advance, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pair_as_triangle]
    have sum : a + (b + 1) = a + 1 + b := by omega
    rw [sum]
    omega

def advanceLoop : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => advanceLoop n (advance p)

theorem advanceLoop_code (n : Nat) (p : Nat × Nat) :
    let out := advanceLoop n p
    pair out.1 out.2 = pair p.1 p.2 + n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [advanceLoop]
    have h := ih (advance p)
    simp only [pair_advance] at h
    dsimp only
    rw [h]
    omega

/-- The two outputs of the literal unpair register loop. -/
theorem advanceLoop_unpair (n : Nat) : advanceLoop n (0, 0) = unpair n := by
  have h := advanceLoop_code n (0, 0)
  have codeZero : pair 0 0 = 0 := rfl
  rw [codeZero, Nat.zero_add] at h
  have same := pair_eq (h.trans (pair_unpair n).symm)
  exact Prod.ext same.1 same.2

theorem pair_surjective (n : Nat) : ∃ a b, pair a b = n :=
  ⟨_, _, pair_unpair n⟩

theorem pair_double (a b : Nat) :
    2 * pair a b = (a + b) * (a + b + 1) + 2 * b := by
  rw [pair_as_triangle, Nat.mul_add, triangle_twice]

theorem left_le (a b : Nat) : a ≤ pair a b := by
  rw [pair_as_triangle, ← diagonalStart_eq]
  exact Nat.le_trans (Nat.le_add_right a b) <|
    Nat.le_trans (diagonalStart_lower (a + b)) (Nat.le_add_right _ b)

theorem unpair_left_le (n : Nat) : (unpair n).1 ≤ n := by
  simpa only [pair_unpair] using left_le (unpair n).1 (unpair n).2

theorem unpair_right_le (n : Nat) : (unpair n).2 ≤ n := by
  simpa only [pair_unpair] using right_le (unpair n).1 (unpair n).2

@[simp] theorem unpair_zero : unpair 0 = (0, 0) := rfl

/-- Successor recurrence for proofs or decoders that visit a diagonal one point at a time. -/
theorem unpair_succ (n : Nat) : unpair (n + 1) = advance (unpair n) := by
  have same := pair_eq ((pair_unpair (n + 1)).trans (by rw [pair_advance, pair_unpair]))
  exact Prod.ext same.1 same.2

end OpenTuring.Encoding.Pairing.Cantor
