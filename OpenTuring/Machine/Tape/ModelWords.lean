module

public import OpenTuring.Machine.Tape.SymbolicWords
public import OpenTuring.Machine.Tape.Scans

@[expose] public section

namespace OpenTuring.Machine.Tape.Model

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def word (v : Nat → M) : List Atom → M
  | [] => 0
  | .bit b :: xs => pushBit b (word v xs)
  | .rep i :: xs => repeatBit true (v i) (word v xs)

/-- Interpret a symbolic tape fragment in front of a supplied model value. -/
noncomputable def wordAfter (v : Nat → M) : List Atom → M → M
  | [], last => last
  | .bit b :: xs, last => pushBit b (wordAfter v xs last)
  | .rep i :: xs, last => repeatBit true (v i) (wordAfter v xs last)

theorem wordAfter_zero (v : Nat → M) (xs) : wordAfter v xs 0 = word v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp only [wordAfter, word, ih]

theorem wordAfter_append (a b : List Atom) (v : Nat → M) (tail) :
    wordAfter v (a++b) tail = wordAfter v a (wordAfter v b tail) := by
  induction a with
  | nil => rfl
  | cons h a ih => cases h <;> simp [wordAfter,ih]

theorem wordAfter_marks (n : Nat) (v : Nat → M) (tail) :
    wordAfter v (List.replicate n (.bit true)) tail = repeatBit true (n : M) tail := by
  induction n with
  | zero => simp [wordAfter]
  | succ n ih => simp [List.replicate_succ, wordAfter, ih]

theorem wordAfter_bits {α : Type*} (xs : List α) (readBit : α → Bool)
    (v w : Nat → M) (tail : M) :
    wordAfter v (xs.map fun x => .bit (readBit x)) tail =
      wordAfter w (xs.map fun x => .bit (readBit x)) tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, wordAfter, ih]

private theorem repeat_cast (n x : Nat) :
    repeatBit true (n : M) (x : M) = ((ones n x : Nat) : M) := by
  induction n with
  | zero => simp [ones]
  | succ n ih => simp [ones,pushBit,ih]

theorem wordAfter_cast (v : Nat → Nat) (xs : List Atom) (tail : Nat) :
    wordAfter (fun i => (v i : M)) xs (tail : M) = (packAfter v xs tail : M) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | bit b =>
      cases b <;> simp [wordAfter, packAfter, ih, pushBit]
    | rep i =>
      simp [wordAfter, packAfter, ih, repeat_cast]

theorem word_cast (v : Nat → Nat) (xs : List Atom) :
    word (fun i => (v i : M)) xs = (pack v xs : M) := by
  simpa only [Nat.cast_zero, wordAfter_zero, packAfter_zero] using
    (wordAfter_cast (M := M) v xs 0)

end OpenTuring.Machine.Tape.Model
