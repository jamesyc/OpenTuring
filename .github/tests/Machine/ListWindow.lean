module
import OpenTuring.Machine.ListWindow.Soundness

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic

open OpenTuring.Machine.ListWindow

-- State false writes a mark and moves right. State true terminates.
private def transition (state _ : Bool) : Bool × Bool × Option Bool :=
  if state then (false, true, none) else (true, true, some true)

private def stop (state : Bool) (_ : List Bool) : Bool := state

example : run1 transition stop 1 false [] [false, false] =
    some (true, [true], [false]) := rfl

example : runHalt transition 2 false [] [false, false] = true := rfl

example : runHalt transition 2 false [] [false] = false := rfl

-- An active move left from the left edge leaves the checked window.
example : step (fun (_ _ : Bool) => (true, false, some true)) false [] [false] =
    none := rfl

example : run transition stop 1 true [] [] = some (true, [], []) := rfl

example : run transition stop 1 true [] [] ≠ some (true, [], [false]) :=
  run_empty_ne_cons transition stop 1 true []

private def config (state : Bool) (_ : List Bool) (_ : Bool) (_ : List Bool) := state
private def fullStep (_ : Bool) : Option Bool := some true

private theorem interior : InteriorStep transition config fullStep := by
  intro q q' left left' bit bit' rest rest' moved
  cases q <;> simp [transition, step] at moved
  · obtain ⟨rfl, _, _⟩ := moved
    rfl

example : ∃ k, 0 < k ∧ k ≤ 1 ∧ stop true [true] = true ∧
    OpenTuring.PartialRun.advance fullStep false k = some true :=
  run1_sound (config := config) (next := fullStep) interior
    (show run1 transition stop 1 false [] [false, false] = some (true, [true], [false]) from rfl)

example : ∃ k < 2, ∃ finish,
    OpenTuring.PartialRun.advance fullStep false k = some finish ∧ finish = true := by
  apply runHalt_sound (config := config) (next := fullStep) (terminal := (· = true)) interior
  · intro q left bit rest left' right' moved
    cases q
    · simp [step, transition] at moved
    · rfl
  · exact (show runHalt transition 2 false [] [false, false] = true from rfl)

example : ∃ k, 0 < k ∧ k ≤ 1 ∧ stop true [true] = true ∧
    Path (fun a b => fullStep a = some b) k false true :=
  run1_path (config := config) (edge := fun a b => fullStep a = some b) interior
    (show run1 transition stop 1 false [] [false, false] = some (true, [true], [false]) from rfl)
