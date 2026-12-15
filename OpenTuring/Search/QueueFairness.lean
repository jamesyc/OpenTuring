module

public import OpenTuring.Machine.Simulation

public section
namespace OpenTuring.Search.QueueFairness
open OpenTuring.Machine.Simulation (Terminates)

/-- A continuing step either opens the next queue or consumes a pending input.
If a specified empty queue must terminate, every starting state at or below
that index terminates too, possibly by halting before reaching it. -/
theorem seek {State : Type u} {next : State → Option State}
    (index pending : State → Nat)
    (moves : ∀ {s t}, next s = some t →
      index t = (if pending s = 0 then index s + 1 else index s) ∧
      pending t ≤ (if pending s = 0 then index s else pending s - 1))
    (target : Nat) (s : State) (bound : index s ≤ target)
    (finish : ∀ t, index t = target → pending t = 0 → Terminates next t) :
    Terminates next s := by
  let rank (s : State) := (target - index s) * (target + 1) + pending s
  induction size : rank s using Nat.strongRecOn generalizing s with
  | ind amount ih =>
    by_cases arrived : index s = target ∧ pending s = 0
    · exact finish s arrived.1 arrived.2
    cases transition : next s with
    | none => exact .stop transition
    | some t =>
      obtain ⟨advanced, bounded⟩ := moves transition
      apply Terminates.advance transition
      have less : index t ≤ target ∧ rank t < rank s := by
        by_cases empty : pending s = 0
        · simp only [empty, ite_true] at advanced bounded
          have before : index s < target := by omega
          have sub : target - index s = target - index t + 1 := by omega
          refine ⟨by omega, ?_⟩
          dsimp only [rank]
          rw [sub, Nat.add_mul, Nat.one_mul, empty, Nat.add_zero]
          omega
        · simp only [empty, ite_false] at advanced bounded
          refine ⟨by omega, ?_⟩
          dsimp only [rank]
          rw [advanced]
          omega
      exact ih _ (size ▸ less.2) t less.1 rfl

end OpenTuring.Search.QueueFairness
