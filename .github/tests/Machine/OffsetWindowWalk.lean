module
import OpenTuring.Machine.Offset.WindowWalk

open OpenTuring.Machine.Offset

private def entry : Window := ⟨0, [], [false]⟩
private def exit : Window := ⟨1, [false], []⟩

-- The walk stops at the right edge of the known tape.
example (left right : Nat) :
    ∃ n ≤ 1, OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard)) (entry.extend left right) n = some (exit.extend left right) := by
  have walked : (Window.runUntil (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 1 entry).forget = some exit := by decide
  obtain ⟨n, bound, ran⟩ := Window.runUntil_sound walked
  exact ⟨n, bound, Window.run_extend ran left right⟩

example : Window.runUntil (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 1 entry = .rightEdge exit := rfl
example : Window.runUntil (⟨1⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 1 entry = .leftEdge entry := rfl
example : Window.runUntil (⟨0⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 1 entry = .halted entry := rfl
example : Window.runUntil (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 0 entry = .fuelExhausted entry := rfl

example : Window.runUntil (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => true) 0 entry = .stopped entry := rfl
example : Window.runUntil (⟨0⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => false) 0 exit = .rightEdge exit := rfl
-- A requested stop takes priority over an edge and is inspected even with zero fuel.
example : Window.runUntil (⟨0⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) (fun _ => true) 0 exit = .stopped exit := rfl
