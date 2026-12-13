module
import OpenTuring.Machine.Tape.SymbolicRun
import OpenTuring.Machine.Tape.SymbolicTrace

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape

private def machine := Machine.ofLiteral .standard 1 6144
private def rows : List (Nat × Bool) := [(0, true)]
private def start : WordConfig := ⟨0, true, [], [.rep 0]⟩
private def finish : WordConfig := ⟨0, true, [.rep 0], []⟩
private abbrev symbolic := symStep machine rows []

private theorem scan {q : Nat} {dir : Bool} (listed : (q, dir) ∈ rows) :
    Slides machine q dir id 1 := by
  have matchRow : (q, dir) = (0, true) := by simpa [rows] using listed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj matchRow
  exact straight_slide (by decide) (by decide)

example : symbolic start = some finish := rfl

example : ¬0 < symStepCost rows [] (fun _ => 0) (fun _ => 0) start := by decide

example : OpenTuring.PartialRun.advance (step machine) (start.decode (fun _ => 0)) 0 = some (finish.decode (fun _ => 0)) :=
  symStep_run_cost (carryStates := []) (carryTicks := fun _ => 0) scan (by simp)
    (c := start) (t := finish) rfl (fun _ => 0)

example : ∃ n, 0 < n ∧ OpenTuring.PartialRun.advance (step machine) (start.decode (fun _ => 1)) n = some (finish.decode (fun _ => 1)) := by
  let cost := symStepCost rows [] (fun _ => 0) (fun _ => 1)
  have first : FirstTrace symbolic start finish := ⟨finish, rfl, .refl _⟩
  obtain ⟨n, positive, costed⟩ := first.costed_positive (cost := cost) (by decide)
  exact ⟨n, positive, costed.realizes (fun eq =>
    symStep_run_cost (carryStates := []) (carryTicks := fun _ => 0) scan (by simp) eq _)⟩
