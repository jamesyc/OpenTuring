module

/-! Binary transitions, independent of the representation of the tape.
An absent row stops execution before any write or motion. -/
@[expose] public section
namespace OpenTuring.Machine.Binary

inductive Direction | left | right
  deriving DecidableEq, Repr

structure Action (Q : Type u) where
  write : Bool
  direction : Direction
  next : Q
  deriving DecidableEq

/-- Construct a literal action after checking its natural-number destination. -/
def Action.checked {n : Nat} (write : Bool) (direction : Direction) (target : Nat)
    (valid : target < n := by decide) : Action (Fin n) :=
  ⟨write, direction, ⟨target, valid⟩⟩

abbrev Transition (Q : Type u) := Q → Bool → Option (Action Q)

end OpenTuring.Machine.Binary
