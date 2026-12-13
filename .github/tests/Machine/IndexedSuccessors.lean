module
import OpenTuring.Verification.IndexedSuccessors

open OpenTuring.Verification IndexedSuccessors

private def row (i : Nat) : Option (List Nat) :=
  if i = 0 then some [1, 2] else some []

-- Both targets share the terminal row at index 1.
example : ∃ next, row 0 = some next ∧ ∀ y ∈ next, y ∈ nodes [0] 2 row := by
  have valid : Interval (fun i => checkRow (fun _ (_ : Nat) => true) (row i)) 0 2 :=
    checkRange_sound (count := 2) (by decide)
  apply closed valid (step := row) (roots := [0]) (x := 0)
  · intro x hx
    simp only [List.mem_singleton] at hx
    exact ⟨0, by decide, by rw [hx]⟩
  · intro i side x accepted
    by_cases h : x = 0
    · exact ⟨0, by decide, by rw [h]⟩
    · exact ⟨1, by decide, by simp [row, h]⟩
  · simp [nodes]

example : checkRow (fun side value : Nat => side == value) (some [0, 1, 2, 3]) = true := by decide
example : checkRow (fun side value : Nat => side == value) (some [0, 1, 2, 9]) = false := by decide
example : checkRow (fun _ (_ : Nat) => true) none = false := rfl
