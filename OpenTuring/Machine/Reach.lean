module

public import OpenTuring.Machine.Simulation

@[expose] public section

namespace OpenTuring.PartialRun

variable {S : Type u} {next : S → Option S} {a b c : S}

/-- Reflexive reachability for the same transition used by `advance`. -/
inductive Moves (next : S → Option S) : S → S → Prop where
  | refl : Moves next s s
  | edge : next s = some t → Moves next t u → Moves next s u

/-- Reachability by at least one defined transition. -/
def Positive (next : S → Option S) (a b : S) : Prop :=
  ∃ s, next a = some s ∧ Moves next s b

theorem Moves.trans (first : Moves next a b) (last : Moves next b c) : Moves next a c := by
  induction first with
  | refl => exact last
  | edge h _ ih => exact .edge h (ih last)

theorem Positive.trans (first : Positive next a b) (last : Positive next b c) :
    Positive next a c := by
  obtain ⟨start, moved, path⟩ := first
  obtain ⟨middle, step, rest⟩ := last
  exact ⟨start, moved, path.trans (.edge step rest)⟩

theorem Moves.prepend_halt (path : Moves next a b) (halt : Machine.Simulation.Terminates next b) :
    Machine.Simulation.Terminates next a := by
  induction path with
  | refl => exact halt
  | edge step _ ih => exact .advance step (ih halt)

theorem Moves.of_advance {n : Nat} (ran : advance next a n = some b) : Moves next a b := by
  induction n generalizing a with
  | zero => cases Option.some.inj ran; exact .refl
  | succ n ih =>
    rw [advance_succ_left] at ran
    cases h : next a with
    | none => simp [h] at ran
    | some s => exact .edge h (ih (by simpa [h] using ran))

theorem Moves.iff_advance : Moves next a b ↔ ∃ n, advance next a n = some b := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0, rfl⟩
    | edge step _ ih =>
      obtain ⟨n, ran⟩ := ih
      exact ⟨n + 1, by rw [advance_succ_left, step]; exact ran⟩
  · rintro ⟨n, ran⟩
    exact .of_advance ran

theorem Positive.iff_advance : Positive next a b ↔ ∃ n, 0 < n ∧ advance next a n = some b := by
  constructor
  · rintro ⟨s, step, rest⟩
    obtain ⟨n, ran⟩ := Moves.iff_advance.mp rest
    exact ⟨n + 1, Nat.zero_lt_succ _, by rw [advance_succ_left, step]; exact ran⟩
  · rintro ⟨n, positive, ran⟩
    cases n with
    | zero => exact absurd positive (Nat.lt_irrefl 0)
    | succ n =>
      rw [advance_succ_left] at ran
      cases h : next a with
      | none => simp [h] at ran
      | some s => exact ⟨s, h, .of_advance (by simpa [h] using ran)⟩

end OpenTuring.PartialRun
