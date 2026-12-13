module
import OpenTuring.Machine.Offset.Window

open OpenTuring.Machine.Offset

-- Digit 7 writes zero, moves right and enters state 1.
private def entry : Window := ⟨0, [], [false]⟩
private def exit : Window := ⟨1, [false], []⟩

example : entry.stepFast (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) = some exit := by decide

example (left right : Nat) :
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step (⟨7⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard)) (entry.extend left right) 1 = some (exit.extend left right) :=
  Window.run_extend (by decide) left right

example : transition (format := OpenTuring.Machine.Packed.RowFormat.standard) true true 511 = none := by decide
example : (transition (format := OpenTuring.Machine.Packed.RowFormat.standard) false true 511).map Fin.val = some 2047 := by decide
example : (transition (format := OpenTuring.Machine.Packed.RowFormat.standard) true false 511).map Fin.val = some 2046 := by decide
example : transition (format := OpenTuring.Machine.Packed.RowFormat.standard) false false 512 = none := by decide
example : transitionCode true false 17 = 70 := by decide
example : digit (⟨2048⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) 0 = 0 ∧ digit (⟨2048⟩ : Table OpenTuring.Machine.Packed.RowFormat.standard) 1 = 1 := by decide
example : digit (Table.ofRows (format := OpenTuring.Machine.Packed.RowFormat.standard) [⟨2047, by decide⟩, ⟨7, by decide⟩]) 1 = 7 := by decide
example : True := by
  fail_if_success have accidentallyUntagged : Table OpenTuring.Machine.Packed.RowFormat.standard := (7 : Nat)
  trivial

example : True := by
  fail_if_success have wrongFormat : Table ⟨12⟩ := Table.ofBits (format := ⟨0⟩) 3
  trivial
