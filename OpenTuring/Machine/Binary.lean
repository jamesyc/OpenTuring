module

public import Mathlib.Computability.TuringMachine.Tape
public import OpenTuring.Machine.Binary.Transition
public import OpenTuring.Machine.PartialRun

/-!
# Binary machines with simultaneous write-and-move transitions

The current square has index zero in Mathlib's two-way infinite tape.
A transition reads that square, writes, and then moves one square.
An undefined entry is detected by the next call to `step`.
-/

@[expose] public section

namespace OpenTuring.Machine.Binary

/-- Explicit conversions keep the table syntax independent of Mathlib tapes. -/
def Direction.toTape : Direction → _root_.Turing.Dir
  | .left => .left
  | .right => .right

def Direction.ofTape : _root_.Turing.Dir → Direction
  | .left => .left
  | .right => .right

@[simp] theorem Direction.toTape_ofTape (d : _root_.Turing.Dir) : (ofTape d).toTape = d := by cases d <;> rfl
@[simp] theorem Direction.ofTape_toTape (d : Direction) : ofTape d.toTape = d := by cases d <;> rfl
@[simp] theorem Direction.toTape_left : Direction.left.toTape = .left := rfl
@[simp] theorem Direction.toTape_right : Direction.right.toTape = .right := rfl
@[simp] theorem Direction.ofTape_left : Direction.ofTape .left = .left := rfl
@[simp] theorem Direction.ofTape_right : Direction.ofTape .right = .right := rfl

structure Configuration (Q : Type u) where
  state : Q
  tape : _root_.Turing.Tape Bool

def step {Q : Type u} (δ : Transition Q) (c : Configuration Q) :
    Option (Configuration Q) :=
  (δ c.state c.tape.head).map fun a =>
    ⟨a.next, (c.tape.write a.write).move a.direction.toTape⟩

/-- A finite run ends exactly when some transition in that run is undefined. -/
theorem advance_none_iff {Q : Type u} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    OpenTuring.PartialRun.advance (step δ) start n = none ↔ ∃ m < n, ∃ c, OpenTuring.PartialRun.advance (step δ) start m = some c ∧
      δ c.state c.tape.head = none := by
  rw [OpenTuring.PartialRun.none_iff]
  simp only [step, Option.map_eq_none_iff]

end OpenTuring.Machine.Binary
