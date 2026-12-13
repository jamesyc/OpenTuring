module
public import Std

/-! One least-significant-bit-first encoding shared by tape adapters. -/
@[expose] public section
namespace OpenTuring.Encoding.Bits

abbrev zeros (n : Nat) : List Bool := List.replicate n false
abbrev ones (n : Nat) : List Bool := List.replicate n true

theorem repeat_slide (b : Bool) (n : Nat) (l : List Bool) :
    List.replicate n b ++ b :: l = b :: (List.replicate n b ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

@[simp] theorem reverse_ones (n : Nat) : (ones n).reverse = ones n := List.reverse_replicate
@[simp] theorem reverse_zeros (n : Nat) : (zeros n).reverse = zeros n := List.reverse_replicate

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Pack a zipper side, with the cell nearest the head first. -/
def bits : List Bool → Nat
  | [] => 0
  | b :: rest => 2 * bits rest + bit b

@[simp] theorem bits_mod (b : Bool) (rest : List Bool) : bits (b :: rest) % 2 = bit b := by
  cases b <;> simp only [bits, bit, Bool.false_eq_true, ↓reduceIte] <;> omega

@[simp] theorem bits_div (b : Bool) (rest : List Bool) : bits (b :: rest) / 2 = bits rest := by
  cases b <;> simp only [bits, bit, Bool.false_eq_true, ↓reduceIte] <;> omega

@[simp] theorem bits_append_zeros (t : List Bool) (n : Nat) : bits (t ++ List.replicate n false) = bits t := by
  induction t with
  | nil =>
    simp only [List.nil_append, bits]
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, bits, bit, Bool.false_eq_true,
        ↓reduceIte, ih, Nat.mul_zero, Nat.add_zero]
  | cons b t ih => simp only [List.cons_append, bits, ih]

@[simp] theorem bits_nil : bits [] = 0 := rfl

/-- Use this orientation when appending the remaining tape to a low-order prefix. -/
theorem bits_cons (b : Bool) (bs : List Bool) :
    bits (b :: bs) = (if b then 1 else 0) + 2 * bits bs := Nat.add_comm ..

theorem bits_div_two (bs : List Bool) : bits bs / 2 = bits bs.tail := by
  cases bs with
  | nil => rfl
  | cons b bs => exact bits_div b bs

theorem bits_mod_two (bs : List Bool) :
    bits bs % 2 = if bs.headD false then 1 else 0 := by
  cases bs with
  | nil => rfl
  | cons b bs => exact bits_mod b bs

theorem bits_append (xs ys : List Bool) :
    bits (xs ++ ys) = bits xs + 2 ^ xs.length * bits ys := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, bits_cons, List.length_cons, Nat.pow_succ, ih,
      Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 (2 ^ bs.length) (bits ys)]

theorem bits_replicate_true (m : Nat) :
    bits (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bits_cons, ih, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    simp only [ite_true]
    omega

theorem bits_lt_pow2 (xs : List Bool) : bits xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [bits_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

end OpenTuring.Encoding.Bits
