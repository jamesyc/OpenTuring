module
import OpenTuring.RegisterMachine.Tape.UnaryController.Window

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryController

-- External two-state machine with a two-cell controller window, not the NF layout.
private def machine : TM 2 where
  trans q _ := if q = 0 then .halt true .right else .go true .left 0

private def word (_ : Nat) : List Bool := [true, false]
private def observation : Segment (w := 2) machine word := ⟨1, 0, 12, 1, 0, 12⟩
private def wrongState : Segment (w := 2) machine word := ⟨1, 0, 12, 1, 1, 12⟩

example : observation.check = true := by decide
example : wrongState.check = false := by decide

example (base : Int) (left right : List Bool) :
    ∃ k, 0 < k ∧ machine.zsteps k (observation.start base left right) =
      observation.finish (by decide) base left right :=
  observation.reaches (fun _ => rfl) (by decide) (by decide) base left right
