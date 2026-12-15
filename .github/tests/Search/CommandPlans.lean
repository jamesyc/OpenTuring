module
import OpenTuring.Search.CommandPlans
import OpenTuring.Search.ProofCommands.Observation

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring.Search.ProofCommands
open OpenTuring.Encoding.Pairing.Cantor

-- A client chooses its own batch growth; no axiom-row count is fixed here.
example (gain : Nat → Nat) (growth : ∀ rank, rank + 1 ≤ gain rank) (word : Word) :
    ∃ epoch rank suffix, epochWord gain epoch = .emit 0 rank :: (word ++ suffix) :=
  epoch_contains gain growth word

-- A detecting source word appears in the actual residual-driven schedule.
example (rows : Rows) (imp : Nat → Nat → Nat) (goal : Nat)
    (gain : Nat → Nat) (growth : ∀ rank, rank + 1 ≤ gain rank)
    (word : Word) (detects : ∀ state, Hit rows imp goal state word) :
    ∃ epoch, ∀ state, Hit rows imp goal state (epochWord gain epoch) :=
  detects_in_epoch rows imp gain growth word detects

-- The synchronization claim uses an arbitrary residual with proved bounds.
example (rest : Nat → Nat) (law : OpenTuring.Search.CantorEpochs.Residual rest)
    (n : Nat) (large : 3 ≤ n) :
    OpenTuring.Search.CantorEpochs.cursor rest (pair (n + 3) (pair 0 n) - 2) =
      pair (n + 3) (pair 0 n) :=
  law.synchronize large

-- The final exposed bottom is excluded from the current pop's observation.
example (rows : Rows) (imp : Nat → Nat → Nat) (top : Nat) (suffix : List Nat) :
    ¬Hit rows imp 2 (feed top ([3, 4] ++ 2 :: suffix)) (pops 2) := by
  apply not_hit_pops_feed rows imp 2 top 2 [3, 4] suffix
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide
