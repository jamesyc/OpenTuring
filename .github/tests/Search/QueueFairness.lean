module

import OpenTuring.Search.Scheduler
import OpenTuring.Search.NatSentinelScheduler

set_option warningAsError true

open OpenTuring.Search
open OpenTuring.Machine.Simulation (Terminates)

-- An already winning candidate stops before any trial, including valid zero.
example : Scheduler.next (0 : Nat) (· == 0) (fun _ _ => (none, 0)) (.initial 0) = none := rfl

-- Zero produced by a successful generic trial is retained, not rejected.
private def readZero (input _ : Nat) : Option Nat × Nat := (some 0, input)

example : Scheduler.next 4 (· == 0) readZero ⟨3, 0, none⟩ = some ⟨4, 3, some 0⟩ := rfl
example : Scheduler.next 4 (· == 0) readZero ⟨4, 3, some 0⟩ = none := rfl

private def edge (old proposal : Nat) : Prop := old = 4 ∧ proposal = 7
private def readSeven (input old : Nat) : Nat × Nat :=
  if old = 4 ∧ 0 < input then (7, input - 1) else (0, 0)

-- The numeric scheduler tests the trial result, not the old incumbent.
-- Zero remains a sentinel: a rejected trial at the first fresh index continues.
example : NatSentinelScheduler.next 4 7 readSeven ⟨0, 0, 7⟩ = some ⟨1, 0, 0⟩ := rfl
example : NatSentinelScheduler.next 4 7 readSeven ⟨1, 0, 0⟩ = none := rfl

private def readMiddle (input old : Nat) : Nat × Nat :=
  if old = 4 then (5, input) else (7, input)

-- A live, nonempty suffix stays on the same index and gets consumed.
example : NatSentinelScheduler.next 4 7 readMiddle ⟨3, 0, 0⟩ = some ⟨4, 3, 5⟩ := rfl
example : NatSentinelScheduler.next 4 7 readMiddle ⟨4, 3, 5⟩ = none := rfl

example : Terminates (NatSentinelScheduler.next 4 7 readSeven) ⟨0, 0, 0⟩ := by
  refine (NatSentinelScheduler.terminates_iff (step := edge) (by decide) (by decide) ?_ ?_ ?_ ?_).2
    (Relation.ReflTransGen.single ⟨rfl, rfl⟩)
  · intro old input
    unfold readSeven
    split <;> simp
  · intro old input
    unfold readSeven
    split
    · rename_i h
      exact .inr ⟨h.1, rfl⟩
    · exact .inl rfl
  · intro proposal h
    exact (by decide : 0 ≠ (4 : Nat)) h.1
  · rintro old proposal ⟨rfl, rfl⟩ tail
    exact ⟨tail + 1, by simp [readSeven]⟩
