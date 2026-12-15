module
public import OpenTuring.Calculus.BinaryImplication

/-! Well-founded interpretation of a binary numerical term language.

Even codes denote application. Codes zero and one are exceptional constants;
positive headers and syntactically diagonal odd codes have separate operations.
The same numeral always receives the same value. No representability or
object-theory choice principle is asserted by this external recursion.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.NumericTerms
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Encoding.Pairing

structure Operations (V : Type u) where
  app : V → V → V
  zero : V
  one : V
  header : V → V
  diagonal : V → V
  witness : V → V → V

def left (n : Nat) : Nat := (Cantor.unpair (n / 2)).2
def right (n : Nat) : Nat := (Cantor.unpair (n / 2)).1

@[simp] theorem left_atom (x y : Nat) : left (atom x y) = x := by
  simp only [left, atom_div, Cantor.unpair_pair]
@[simp] theorem right_atom (x y : Nat) : right (atom x y) = y := by
  simp only [right, atom_div, Cantor.unpair_pair]
@[simp] theorem left_imp (x y : Nat) : left (imp x y) = x := by
  simp only [left, imp_div, Cantor.unpair_pair]
@[simp] theorem right_imp (x y : Nat) : right (imp x y) = y := by
  simp only [right, imp_div, Cantor.unpair_pair]

variable {V : Type u}

def value (ops : Operations V) (n : Nat) : V :=
  if n = 0 then ops.zero
  else if n = 1 then ops.one
  else if n % 2 = 0 then ops.app (value ops (left n)) (value ops (right n))
  else if left n = 0 then ops.header (value ops (right n))
  else if left n = right n then ops.diagonal (value ops (left n))
  else ops.witness (value ops (left n)) (value ops (right n))
termination_by n
decreasing_by
  all_goals
    first
    | have h := Cantor.unpair_right_le (n / 2); dsimp [left]; omega
    | have h := Cantor.unpair_left_le (n / 2); dsimp [right]; omega

@[simp] theorem value_zero (ops : Operations V) : value ops 0 = ops.zero := by
  rw [value]
  simp

@[simp] theorem value_one (ops : Operations V) : value ops 1 = ops.one := by
  rw [value]
  simp

private theorem atom_ne_one (a b : Nat) : atom a b ≠ 1 := by
  intro h
  have hm := atom_mod a b
  rw [h] at hm
  contradiction

/-- The exceptional zero term is compatible with application precisely when
its chosen denotation is idempotent at itself. -/
theorem value_atom (ops : Operations V) (zero_fixed : ops.app ops.zero ops.zero = ops.zero)
    (a b : Nat) : value ops (atom a b) = ops.app (value ops a) (value ops b) := by
  by_cases zero : atom a b = 0
  · have ha := atom_left_le a b
    have hb := atom_right_le a b
    have az : a = 0 := by omega
    have bz : b = 0 := by omega
    subst a
    subst b
    simpa only [atom_zero, value_zero] using zero_fixed.symm
  · rw [value]
    simp only [zero, atom_ne_one, atom_mod, left_atom, right_atom, ite_false, ite_true]

/-- Positive headers never collide with the exceptional code one. -/
theorem value_header (ops : Operations V) {c : Nat} (positive : 0 < c) :
    value ops (imp 0 c) = ops.header (value ops c) := by
  have hz : imp 0 c ≠ 0 := Nat.ne_of_gt (imp_pos 0 c)
  have ho : imp 0 c ≠ 1 := by
    have hc := atom_ge_two_of_right_pos 0 positive
    change atom 0 c + 1 ≠ 1
    omega
  rw [value]
  simp only [hz, ho, imp_mod, left_imp, right_imp, ite_false, ite_true]
  rfl

/-- Positive left children distinguish diagonal selection from ordinary
separating witnesses by raw code, even when two values happen to coincide. -/
theorem value_witness (ops : Operations V) {a : Nat} (positive : 0 < a) (b : Nat) :
    value ops (imp a b) =
      if a = b then ops.diagonal (value ops a) else ops.witness (value ops a) (value ops b) := by
  have hz : imp a b ≠ 0 := Nat.ne_of_gt (imp_pos a b)
  have ho : imp a b ≠ 1 := by
    have hc := atom_ge_two_of_left_pos b positive
    change atom a b + 1 ≠ 1
    omega
  rw [value]
  simp only [hz, ho, imp_mod, left_imp, right_imp, Nat.ne_of_gt positive, ite_false]
  rfl

@[simp] theorem value_diagonal (ops : Operations V) {a : Nat} (positive : 0 < a) :
    value ops (imp a a) = ops.diagonal (value ops a) := by
  rw [value_witness ops positive]
  exact ite_eq_left rfl

end OpenTuring.Calculus.Applicative.NumericTerms
