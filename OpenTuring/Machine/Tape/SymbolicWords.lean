module

public import OpenTuring.Machine.Tape.Symbolic

/-! Packing a finite symbolic tape fragment in front of a supplied tail. -/

@[expose] public section

namespace OpenTuring.Machine.Tape

def packAfter (v : Nat → Nat) : List Atom → Nat → Nat
  | [], tail => tail
  | .bit b :: xs, tail => 2*packAfter v xs tail + b.toNat
  | .rep i :: xs, tail => ones (v i) (packAfter v xs tail)

theorem packAfter_zero (v) (xs) : packAfter v xs 0 = pack v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [packAfter, pack, ih]

theorem packAfter_append (a b : List Atom) (v) (tail) :
    packAfter v (a++b) tail = packAfter v a (packAfter v b tail) := by
  induction a with
  | nil => rfl
  | cons h a ih => cases h <;> simp [packAfter,ih]

theorem packAfter_marks (n : Nat) (v) (tail) :
    packAfter v (List.replicate n (.bit true)) tail = ones n tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packAfter, ones, ih]

theorem packAfter_bits {α : Type u} (xs : List α) (readBit : α → Bool)
    (v w : Nat → Nat) (tail : Nat) :
    packAfter v (xs.map fun x => .bit (readBit x)) tail =
      packAfter w (xs.map fun x => .bit (readBit x)) tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, packAfter, ih]

theorem ones_add (n m x : Nat) : ones (n+m) x = ones n (ones m x) := by
  induction n with
  | zero => simp [ones]
  | succ n ih => simp [Nat.succ_add,ones,ih]

end OpenTuring.Machine.Tape
