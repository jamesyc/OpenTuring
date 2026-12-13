module
import OpenTuring.Verification.Worklist.Completeness

set_option warningAsError true

assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.ZF.Axioms OpenTuring.Machine.Packed

open OpenTuring.Verification.Worklist

-- Cycles and duplicate edges consume seven removals for three distinct nodes.
private def graph : Nat → Option (List Nat)
  | 0 => some [1, 1]
  | 1 => some [0, 2]
  | 2 => some [2, 0]
  | _ => none

private theorem graph_rows (x : Nat) (listed : x ∈ [0, 1, 2]) :
    ∃ children, graph x = some children ∧
      (∀ y ∈ children, y ∈ [0, 1, 2]) ∧ children.length ≤ 2 := by
  have cases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using listed
  rcases cases with rfl | rfl | rfl
  all_goals refine ⟨_, rfl, ?_, by decide⟩
  all_goals
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy ⊢
    omega

example : check graph (1 + [0, 1, 2].length * 2) 0 = true :=
  check_complete [0, 1, 2] 2 (by simp) graph_rows (by decide)

example : (inspect graph 6 0).result = .exhausted [2, 1, 0] [1] 6 := by decide
example : (inspect graph 7 0).result = .closed [2, 1, 0] 7 := by decide
example : graph 10 = none := rfl

-- Supplied node lists may contain duplicates, and extra fuel is allowed.
example : check graph 20 0 = true := by
  apply check_complete [0, 1, 1, 2] 2 (by simp) ?_ (by decide)
  intro x hx
  obtain ⟨children, decoded, closed, bounded⟩ := graph_rows x (by simpa using hx)
  exact ⟨children, decoded, fun y hy => by simpa using closed y hy, bounded⟩

-- Zero branching requires only the initial removal, in any universe.
example {α : Type u} [DecidableEq α] (start : α) :
    check (fun _ : α => some []) 1 start = true := by
  apply check_complete [start] 0 (by simp) ?_ (by simp)
  exact fun _ _ => ⟨[], rfl, by simp, by simp⟩
