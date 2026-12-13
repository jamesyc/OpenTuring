module
public import OpenTuring.Machine.Packed
public import OpenTuring.Encoding.Bits
@[expose] public section

namespace OpenTuring.Machine.Tape.Encoding

open OpenTuring.Encoding.Bits

open OpenTuring.Machine.Packed

def atRight (q : Nat) (left right : List Bool) : Configuration :=
  ⟨q, bits left, bits right⟩

def atLeft (q : Nat) (left right : List Bool) : Configuration :=
  atRight q left.tail (left.headD false :: right)

@[simp] theorem atRight_pad (q : Nat) (l r : List Bool) (n : Nat) :
    atRight q l (r ++ zeros n) = atRight q l r := by
  simp only [atRight, bits_append_zeros]

@[simp] theorem atLeft_pad (q : Nat) (l r : List Bool) (n : Nat) :
    atLeft q l (r ++ zeros n) = atLeft q l r := by
  simp only [atLeft, ← List.cons_append, atRight_pad]

/-- Unary registers, with each positive block preceded by a separator. -/
def registers (vs : List Nat) : List Bool :=
  vs.flatMap (fun v => false :: ones (v + 1))

def reverseRegisters (vs : List Nat) : List Bool :=
  vs.flatMap (fun v => ones (v + 1) ++ [false])

@[simp] theorem registers_cons (v : Nat) (vs : List Nat) :
    registers (v :: vs) = false :: true :: (ones v ++ registers vs) := rfl

@[simp] theorem reverseRegisters_cons (v : Nat) (vs : List Nat) :
    reverseRegisters (v :: vs) = true :: (ones v ++ false :: reverseRegisters vs) := by
  simp only [reverseRegisters, List.flatMap_cons, List.replicate_succ, List.cons_append,
    List.append_assoc, List.nil_append]

@[simp] theorem registers_append (vs ws : List Nat) :
    registers (vs ++ ws) = registers vs ++ registers ws := List.flatMap_append

@[simp] theorem reverseRegisters_append (vs ws : List Nat) :
    reverseRegisters (vs ++ ws) = reverseRegisters vs ++ reverseRegisters ws := List.flatMap_append

theorem registers_reverse (vs : List Nat) : (registers vs).reverse = reverseRegisters vs.reverse := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [registers_cons, List.reverse_cons, List.reverse_append, reverse_ones, ih,
      reverseRegisters, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_succ]
    simp only [List.append_assoc, repeat_slide, List.append_nil]

theorem reverseRegisters_reverse (vs : List Nat) :
    (reverseRegisters vs).reverse = registers vs.reverse := by
  have h := registers_reverse vs.reverse
  rw [List.reverse_reverse] at h
  rw [← h, List.reverse_reverse]

end OpenTuring.Machine.Tape.Encoding
