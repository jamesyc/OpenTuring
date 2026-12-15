module

public import OpenTuring.Encoding.Pairing.Cantor

/-! Finite stacks encoded by iterated Cantor pairing, with an arbitrary
numerical tail. A length or a separate stack discipline is required when
zero is allowed as an element; these lemmas do not assume injectivity of
zero-terminated lists. -/

@[expose] public section
namespace OpenTuring.Encoding.Pairing.Cantor

/-- Prepend a list to an arbitrary numerical tail. -/
def pack : List Nat → Nat → Nat
  | [], tail => tail
  | x :: xs, tail => pair x (pack xs tail)

@[simp] theorem pack_nil (tail : Nat) : pack [] tail = tail := rfl
@[simp] theorem pack_cons (x : Nat) (xs : List Nat) (tail : Nat) :
    pack (x :: xs) tail = pair x (pack xs tail) := rfl

theorem pack_append (xs ys : List Nat) (tail : Nat) :
    pack (xs ++ ys) tail = pack xs (pack ys tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, pack, ih]

theorem tail_le_pack (xs : List Nat) (tail : Nat) : tail ≤ pack xs tail := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans ih (right_le x _)

theorem pack_pos (xs : List Nat) {tail : Nat} (positive : 0 < tail) :
    0 < pack xs tail := Nat.lt_of_lt_of_le positive (tail_le_pack xs tail)

/-- Borrowing one unit from a positive right coordinate stays on the same
Cantor diagonal and increases the left coordinate by one. -/
theorem pair_borrow (x y : Nat) : pair x (y + 1) - 1 = pair (x + 1) y := by
  rw [pair_as_triangle, pair_as_triangle]
  have diagonal : x + (y + 1) = x + 1 + y := by omega
  rw [diagonal]
  omega

/-- A single subtraction propagates through every element of a packed stack
whose numerical tail is positive. -/
theorem pack_borrow (xs : List Nat) {tail : Nat} (positive : 0 < tail) :
    pack xs tail - 1 = pack (xs.map (· + 1)) (tail - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have tailPositive := pack_pos xs positive
      have shape : pack xs tail = (pack xs tail - 1) + 1 := by omega
      simp only [List.map_cons, pack]
      rw [shape, pair_borrow]
      rw [ih]

end OpenTuring.Encoding.Pairing.Cantor
