module

public import Std

/-! Finite runs of deterministic partial transition systems. -/

@[expose] public section

namespace OpenTuring.PartialRun

variable {α : Type u} {β : Type v}

/-- Apply exactly `n` transitions, returning `none` immediately if a transition
is undefined. The remaining fuel is never traversed after the run stops. -/
def advance (next : α → Option α) : α → Nat → Option α
  | start, 0 => some start
  | start, n + 1 => (next start).bind (fun state => advance next state n)

@[simp] theorem advance_zero (next : α → Option α) (start : α) :
    advance next start 0 = some start := rfl

theorem advance_succ_left (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (next start).bind (fun s => advance next s n) := rfl

@[simp] theorem advance_succ (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (advance next start n).bind next := by
  induction n generalizing start with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance_succ_left, advance_succ_left, Option.bind_assoc]
    exact congrArg ((next start).bind) (funext fun state => ih state)

theorem advance_append (next : α → Option α) (start : α) (m n : Nat) :
    advance next start (m + n) = (advance next start m).bind (fun s => advance next s n) := by
  induction n with
  | zero => change advance next start m = (advance next start m).bind some; simp
  | succ n ih =>
    rw [Nat.add_succ, advance_succ, ih, Option.bind_assoc]
    exact congrArg ((advance next start m).bind) (funext fun state => (advance_succ next state n).symm)

theorem advance_join {next : α → Option α} {start middle finish : α} {m n : Nat}
    (first : advance next start m = some middle) (second : advance next middle n = some finish) :
    advance next start (m + n) = some finish := by
  rw [advance_append, first]
  exact second

/-- An absent configuration records an earlier undefined transition. -/
theorem none_iff (next : α → Option α) (start : α) (n : Nat) :
    advance next start n = none ↔
      ∃ m < n, ∃ s, advance next start m = some s ∧ next s = none := by
  induction n with
  | zero => change some start = none ↔ _; simp
  | succ n ih =>
    rw [advance_succ]
    constructor
    · intro h
      cases e : advance next start n with
      | none =>
        obtain ⟨m, hm, s, hs, stop⟩ := ih.mp e
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), s, hs, stop⟩
      | some s =>
        exact ⟨n, Nat.lt_succ_self n, s, e, by simpa [e] using h⟩
    · rintro ⟨m, hm, s, hs, stop⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · rw [ih.mpr ⟨m, hlt, s, hs, stop⟩]
        rfl
      · simpa [hs] using stop

/-- Remove a successful prefix of a run ending at an undefined transition. -/
theorem remaining_of_halted_run {next : α → Option α} {start middle finish : α} {k n : Nat}
    (initialRun : advance next start k = some middle) (ran : advance next start n = some finish)
    (stopped : next finish = none) : k ≤ n ∧ advance next middle (n - k) = some finish := by
  have bound : k ≤ n := Nat.le_of_not_gt fun later => by
    have missing := (none_iff next start k).mpr ⟨n, later, finish, ran, stopped⟩
    rw [initialRun] at missing
    cases missing
  refine ⟨bound, ?_⟩
  have entire := advance_append next start k (n - k)
  rw [Nat.add_sub_of_le bound, ran, initialRun] at entire
  exact entire.symm

/-- A projection that commutes with each transition commutes with every finite run. -/
theorem advance_map {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) (n : Nat) :
    (advance next start n).map project = advance step (project start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_succ, advance_succ]
    rw [← ih]
    cases e : advance next start n with
    | none => rfl
    | some s => exact commutes s

/-- A map preserving successful transitions preserves every successful finite run.
The target may continue at states where the source has no transition. -/
theorem advance_preserves {next : α → Option α} {step : β → Option β}
    (project : α → β)
    (preserves : ∀ {s t}, next s = some t → step (project s) = some (project t))
    {start finish : α} {n : Nat} (ran : advance next start n = some finish) :
    advance step (project start) n = some (project finish) := by
  induction n generalizing start with
  | zero => exact congrArg (Option.map project) ran
  | succ n ih =>
    rw [advance_succ_left] at ran ⊢
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [preserves first]
    exact ih rest

/-- Stop after a finite number of successful transitions. -/
def Halts (next : α → Option α) (start : α) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none

/-- Termination together with a property of the final configuration. The final
state remains observable even though the next transition is undefined. -/
def HaltsWith (next : α → Option α) (start : α) (post : α → Prop) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none ∧ post finish

theorem HaltsWith.halts {next : α → Option α} {start : α} {post : α → Prop}
    (result : HaltsWith next start post) : Halts next start := by
  obtain ⟨n, finish, ran, stopped, _⟩ := result
  exact ⟨n, finish, ran, stopped⟩

theorem HaltsWith.mono {next : α → Option α} {start : α} {post result : α → Prop}
    (run : HaltsWith next start post) (implies : ∀ s, post s → result s) :
    HaltsWith next start result := by
  obtain ⟨n, finish, ran, stopped, output⟩ := run
  exact ⟨n, finish, ran, stopped, implies finish output⟩

@[simp] theorem haltsWith_true {next : α → Option α} {start : α} :
    HaltsWith next start (fun _ => True) ↔ Halts next start := by
  constructor
  · exact HaltsWith.halts
  · rintro ⟨n, finish, ran, stopped⟩
    exact ⟨n, finish, ran, stopped, trivial⟩

/-- Prepending a run retains the same result postcondition. -/
theorem HaltsWith.prepend {next : α → Option α} {start middle : α} {post : α → Prop}
    {n : Nat} (front : advance next start n = some middle)
    (rest : HaltsWith next middle post) : HaltsWith next start post := by
  obtain ⟨k, finish, ran, stopped, output⟩ := rest
  exact ⟨n + k, finish, advance_join front ran, stopped, output⟩

theorem haltsWith_iff_of_advance {next : α → Option α} {start middle : α}
    {n : Nat} (front : advance next start n = some middle) (post : α → Prop) :
    HaltsWith next start post ↔ HaltsWith next middle post := by
  constructor
  · rintro ⟨total, finish, ran, stopped, output⟩
    exact ⟨total - n, finish, (remaining_of_halted_run front ran stopped).2, stopped, output⟩
  · exact HaltsWith.prepend front

/-- A commuting projection transports terminal results as well as termination. -/
theorem haltsWith_map_iff {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) (post : β → Prop) :
    HaltsWith next start (fun finish => post (project finish)) ↔
      HaltsWith step (project start) post := by
  constructor
  · rintro ⟨n, finish, ran, stopped, output⟩
    refine ⟨n, project finish, ?_, ?_, output⟩
    · rw [← advance_map project commutes, ran]; rfl
    · rw [← commutes, stopped]; rfl
  · rintro ⟨n, finish, ran, stopped, output⟩
    rw [← advance_map project commutes] at ran
    obtain ⟨original, sourceRun, same⟩ := Option.map_eq_some_iff.mp ran
    refine ⟨n, original, sourceRun, ?_, by simpa only [same] using output⟩
    have mapped : (next original).map project = none := by rw [commutes, same, stopped]
    exact Option.map_eq_none_iff.mp mapped

/-- Removing a successful prefix preserves and reflects eventual halting. -/
theorem halts_iff_of_advance {next : α → Option α} {start middle : α} {n : Nat}
    (front : advance next start n = some middle) : Halts next start ↔ Halts next middle := by
  constructor
  · rintro ⟨total, finish, ran, stop⟩
    exact ⟨total - n, finish, (remaining_of_halted_run front ran stop).2, stop⟩
  · rintro ⟨rest, finish, ran, stop⟩
    exact ⟨n + rest, finish, advance_join front ran, stop⟩

/-- A run halts precisely when some finite execution has no resulting state. -/
theorem halts_iff_exists_none {next : α → Option α} {start : α} :
    Halts next start ↔ ∃ n, advance next start n = none := by
  constructor
  · rintro ⟨n, finish, ran, stop⟩
    exact ⟨n + 1, (none_iff ..).mpr ⟨n, Nat.lt_succ_self _, finish, ran, stop⟩⟩
  · rintro ⟨n, stopped⟩
    obtain ⟨m, _, finish, ran, stop⟩ := (none_iff ..).mp stopped
    exact ⟨m, finish, ran, stop⟩

/-- A commuting step map preserves and reflects halting on each source state. -/
theorem halts_map_iff {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) :
    Halts next start ↔ Halts step (project start) := by
  simp only [halts_iff_exists_none, ← advance_map project commutes, Option.map_eq_none_iff]

/-- Lift a one-step invariant through any successful run. -/
theorem invariant {next : α → Option α} {P : α → Prop}
    (step : ∀ {s t}, P s → next s = some t → P t) {start finish : α}
    (initial : P start) {n : Nat} (run : advance next start n = some finish) : P finish := by
  induction n generalizing start with
  | zero => cases Option.some.inj run; exact initial
  | succ n ih =>
    rw [advance_succ_left] at run
    cases h : next start with
    | none => simp [h] at run
    | some s => exact ih (step initial h) (by simpa [h] using run)

/-- Revisiting the same complete configuration after a positive number of steps
gives arbitrarily long runs and excludes a halt. -/
theorem not_halts_of_repeat {next : α → Option α} {s : α} {period : Nat}
    (positive : 0 < period) (loop : advance next s period = some s) : ¬ Halts next s := by
  have repeatRun (k : Nat) : advance next s (k * period) = some s := by
    induction k with
    | zero => simp only [Nat.zero_mul, advance_zero]
    | succ k ih => simpa only [Nat.succ_mul] using advance_join ih loop
  rintro ⟨n, terminal, run, stopped⟩
  have enough : n < (n + 1) * period := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_right _ positive)
  have absent := (none_iff next s _).mpr ⟨n, enough, terminal, run, stopped⟩
  rw [repeatRun] at absent
  contradiction

end OpenTuring.PartialRun
