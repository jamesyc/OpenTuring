module
import OpenTuring.Logic.Membership.SortedOperations

open OpenTuring.Logic.Membership.SortedFormula

variable {V : Type u} (domain : Nat → V → Prop) (mem : Nat → V → V → Prop) (env : Fin 3 → V)

private def sorts : Fin 3 → Nat := fun i => if i.val = 2 then 2 else 0
private def next (a b : Nat) : Prop := b = a + 1

example :
    (orderedPair (types := sorts) (Adjacent := next) 1 0 1 2 rfl rfl rfl).Holds domain mem env ↔
      OrderedPair domain mem 0 1 (env 0) (env 1) (env 2) := by
  exact holds_orderedPair domain mem (types := sorts) (Adjacent := next) 1 0 1 2 rfl rfl rfl env

example :
    (orderedPair (types := sorts) (Adjacent := next) 1 0 0 2 rfl rfl rfl).Holds domain mem env ↔
      OrderedPair domain mem 0 1 (env 0) (env 0) (env 2) := by
  exact holds_orderedPair domain mem (types := sorts) (Adjacent := next) 1 0 0 2 rfl rfl rfl env

example :
    (singleton (types := sorts) (Adjacent := fun a b => b = a + 2) 0 2 rfl).Holds domain mem env ↔
      ∀ x, domain 0 x → (mem 0 x (env 2) ↔ x = env 0) := by
  exact holds_singleton domain mem (types := sorts) (Adjacent := fun a b => b = a + 2) 0 2 rfl env
