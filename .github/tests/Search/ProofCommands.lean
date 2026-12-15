module
import OpenTuring.Search.ProofCommands
import OpenTuring.Calculus.BinaryImplication

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms

open OpenTuring.Search.ProofCommands
open OpenTuring.Calculus.BinaryImplication

-- A small row system forces the compiler to use detachment, not only a row.
private def rows : Rows where
  values _ _ _ := [imp 4 2, 4]
  zeroWidth := 2
  zero_length _ _ := rfl

private theorem imp_nonzero (a b : Nat) : imp a b ≠ 0 := Nat.ne_of_gt (imp_pos a b)

private theorem derived : rows.Derives imp 2 := by
  apply OpenTuring.Calculus.Detachment.Derived.mp (x := 4)
  · exact .base (.inr ⟨0, 0, 1, by decide, by simp [rows]⟩)
  · exact .base (.inr ⟨0, 0, 1, by decide, by simp [rows]⟩)

example (top cache parameter : Nat) (stack : List Nat) :
    run rows imp ⟨top, stack, cache, parameter⟩ (reset rows) =
      ⟨0, top :: stack, 0, 0⟩ :=
  reset_run rows imp imp_eq imp_nonzero top stack cache parameter

-- Compilation preserves arbitrary incoming data, with the precise saved top.
example : ∃ word, ∀ top stack cache parameter,
    run rows imp ⟨top, stack, cache, parameter⟩ word =
      ⟨2, top :: stack, 0, 0⟩ :=
  compile rows imp imp_eq imp_nonzero derived

-- Hit observes the cache immediately before a pop, not the final top alone.
example : ∃ word, ∀ s, Hit rows imp 2 s word :=
  compiled_detects rows imp imp_eq imp_nonzero derived
