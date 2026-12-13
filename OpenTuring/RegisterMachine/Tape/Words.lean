module
public import OpenTuring.Machine.Tape.Scans
public import OpenTuring.Compiler.ControlWords
@[expose] public section

namespace OpenTuring.Arithmetic.Machine

open OpenTuring.Machine.Packed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace Reference

noncomputable def cell (state : Nat) (left right : M) : M := encode (state : M) left right

noncomputable def registers : List M → M → M
  | [], tail => tail
  | v::vs, tail => pushBit false (repeatBit true (v+1) (registers vs tail))

noncomputable def reverseRegisters : List M → M → M
  | [], tail => tail
  | v::vs, tail => repeatBit true (v+1) (pushBit false (reverseRegisters vs tail))

@[simp] theorem registers_append (a b : List M) (tail : M) :
    registers (a++b) tail = registers a (registers b tail) := by
  induction a with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append,registers,ih]

@[simp] theorem reverseRegisters_append (a b : List M) (tail : M) :
    reverseRegisters (a++b) tail = reverseRegisters a (reverseRegisters b tail) := by
  induction a with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append,reverseRegisters,ih]

theorem registers_with_end (values : List M) (tail : M) :
    registers values (pushBit false tail) = pushBit false (reverseRegisters values tail) := by
  induction values with
  | nil => rfl
  | cons v values ih => simp only [registers,reverseRegisters,ih]

theorem repeatZero_slide (n tail : M) :
    repeatBit false (n+1) tail = repeatBit false n (pushBit false tail) := by
  rw [repeatBit_push,repeatBit_succ]

end Reference
end OpenTuring.Arithmetic.Machine
