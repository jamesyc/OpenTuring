module
import OpenTuring.Machine.Tape.ModelReplay
import OpenTuring.Machine.Tape.StandardReplay
import OpenTuring.Machine.Tape.SymbolicRun
meta import OpenTuring.Machine.Packed

open OpenTuring.Arithmetic.Machine (replay_of_run)

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape OpenTuring.Arithmetic.Machine

private def start : WordConfig := ⟨0, true, [], [.rep 0]⟩
private def finish : WordConfig := ⟨0, true, [.rep 0], []⟩
private def rows : List (Nat × Bool) := [(0, true)]
private def value (_ : Nat) := 2

private def ReplayChecks {format : RowFormat} (m : Machine format) : Prop :=
  Model.RealizesIn (M := Nat) m start finish ∧
    clock (M := Nat) m 2 (encodeLiteral (start.decode value)) = encodeLiteral (finish.decode value)

private theorem replay {format : RowFormat} (m : Machine format)
    (active : 0 < m.workingStates) (row : m.table.lookup 1 = 3) : ReplayChecks m := by
  have listed {q : Nat} {dir : Bool} (h : (q, dir) ∈ rows) : q = 0 ∧ dir = true := by
    simpa [rows] using h
  have edge : symStep m rows [] start = some finish := rfl
  have modelStep {a b : WordConfig} (eq : symStep m rows [] a = some b) :
      Model.RealizesIn (M := Nat) m a b := by
    refine Model.symbolic_step (machine := m) (straightRows := rows) (carryStates := []) ?_ ?_ eq
    · intro q dir h n rear front
      obtain ⟨rfl, rfl⟩ := listed h
      exact Model.straight (machine := m) (dir := true) active row n rear front
    · intro q absent
      simp at absent
  have straight {q : Nat} {dir : Bool} (h : (q, dir) ∈ rows) : Slides m q dir id 1 := by
    obtain ⟨rfl, rfl⟩ := listed h
    exact straight_slide (machine := m) (d := true) active row
  have literal : OpenTuring.PartialRun.advance (step m) (start.decode value) 2 = some (finish.decode value) :=
    symStep_run_cost (machine := m) (straightRows := rows) (carryStates := [])
      (carryTicks := fun _ => 0) straight (by intro q absent; simp at absent) edge value
  refine ⟨Model.trace_model (machine := m) modelStep (.step edge), ?_⟩
  simpa only [FFL.FirstOrder.Arithmetic.natCast_nat] using replay_of_run (M := Nat) m literal

example : ReplayChecks (Machine.ofLiteral ⟨3⟩ 1 96) := replay _ (by decide) (by decide)
example : ReplayChecks (Machine.ofLiteral ⟨12⟩ 1 49152) := replay _ (by decide) (by decide)

#guard OpenTuring.PartialRun.advance (step (Machine.ofLiteral ⟨3⟩ 1 96)) ⟨0, 0, 3⟩ 2 == some ⟨0, 3, 0⟩
#guard OpenTuring.PartialRun.advance (step (Machine.ofLiteral ⟨12⟩ 1 49152)) ⟨0, 0, 3⟩ 2 == some ⟨0, 3, 0⟩
