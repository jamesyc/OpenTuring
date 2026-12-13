module
public import OpenTuring.Machine.Packed
@[expose] public section

namespace OpenTuring.Machine.Tape

open OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- Both sides are packed with the nearest bit first. The front includes
the scanned cell; the rear starts one cell behind it in the given direction. -/
def facing (q : Nat) (right : Bool) (rear front : Nat) : Configuration :=
  if right then ⟨q, rear, front⟩
  else ⟨q, front / 2, 2 * rear + front % 2⟩

def ones : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => 2 * ones n x + 1

theorem ones_push (n x : Nat) : ones n (2*x+1) = 2 * ones n x + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones, ih]

/-- A local move transfers one mark from the front to the rear, across
a fixed string represented by the function `back`. -/
def Slides (machine : Machine format) (q : Nat) (d : Bool) (back : Nat → Nat) (ticks : Nat) : Prop :=
  ∀ rear front, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (facing q d (back rear) (2*front+1)) ticks =
    some (facing q d (back (2*rear+1)) front)

theorem slide_many {machine : Machine format} {q ticks : Nat} {d : Bool} {back : Nat → Nat}
    (localMove : Slides machine q d back ticks) (n x y : Nat) :
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (facing q d (back x) (ones n y)) (n*ticks) =
      some (facing q d (back (ones n x)) y) := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * ticks) ticks]
    simp only [ones]
    rw [← ones_push n x]
    exact OpenTuring.PartialRun.advance_join (localMove x (ones n y)) (ih (2*x+1))

theorem straight_slide {machine : Machine format} {q : Nat} {d : Bool}
    (lt : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + 1) = 4*q+2+d.toNat) :
    Slides machine q d id 1 := by
  have lt' : ¬machine.workingStates ≤ q := Nat.not_le_of_lt lt
  intro rear front
  cases d <;> simp only [OpenTuring.PartialRun.advance, facing, step, lt', ↓reduceIte, id_eq,
    Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true] at *
  all_goals simp [row, Nat.add_mod, Nat.add_div, Nat.mul_mod] <;> omega

end OpenTuring.Machine.Tape
