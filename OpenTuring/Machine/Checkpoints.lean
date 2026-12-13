module

public import OpenTuring.Machine.PartialRun

/-! Checkpoints for finite runs of a partial transition system. Each entry
gives the length of the next segment and its expected endpoint. -/

@[expose] public section

namespace OpenTuring.PartialRun

variable {State : Type u}

abbrev Schedule (State : Type u) := List (Nat × State)

namespace Schedule

def steps (schedule : Schedule State) : Nat :=
  schedule.foldr (fun segment total => segment.1 + total) 0

def finish (schedule : Schedule State) (start : State) : State :=
  schedule.foldl (fun _ segment => segment.2) start

/-- Each entry is checked from the previous checkpoint. -/
inductive Valid (next : State → Option State) : State → Schedule State → Prop
  | nil (start : State) : Valid next start []
  | cons {start checkpoint : State} {n : Nat} {rest : Schedule State}
      (segment : advance next start n = some checkpoint) (tail : Valid next checkpoint rest) :
      Valid next start ((n, checkpoint) :: rest)

def checkSegment (next : State → Option State) (eq : State → State → Bool)
    (start : State) (n : Nat) (checkpoint : State) : Bool :=
  ((advance next start n).map (eq · checkpoint)).getD false

theorem checkSegment_sound {next : State → Option State} {eq : State → State → Bool}
    (sound : ∀ x y, eq x y = true → x = y) {start checkpoint : State} {n : Nat}
    (checked : checkSegment next eq start n checkpoint = true) :
    advance next start n = some checkpoint := by
  cases ran : advance next start n with
  | none => simp [checkSegment, ran] at checked
  | some finish =>
    simp only [checkSegment, ran, Option.map_some, Option.getD_some] at checked
    rw [sound _ _ checked]

def check (next : State → Option State) (eq : State → State → Bool) :
    State → Schedule State → Bool
  | _, [] => true
  | start, (n, checkpoint) :: rest =>
    checkSegment next eq start n checkpoint && check next eq checkpoint rest

theorem check_sound {next : State → Option State} {eq : State → State → Bool}
    (sound : ∀ x y, eq x y = true → x = y) {schedule : Schedule State} {start : State}
    (checked : check next eq start schedule = true) : Valid next start schedule := by
  induction schedule generalizing start with
  | nil => exact .nil start
  | cons segment rest ih =>
    rcases segment with ⟨n, checkpoint⟩
    simp only [check, Bool.and_eq_true] at checked
    exact .cons (checkSegment_sound sound checked.1) (ih checked.2)

theorem Valid.advance_eq {next : State → Option State} {start : State} {schedule : Schedule State}
    (valid : Valid next start schedule) :
    advance next start schedule.steps = some (schedule.finish start) := by
  induction valid with
  | nil => rfl
  | cons segment _ ih =>
    exact advance_join segment ih

/-- A verified prefix preserves and reflects halting. -/
theorem Valid.halts_iff {next : State → Option State} {start : State} {schedule : Schedule State}
    (valid : Valid next start schedule) : Halts next start ↔ Halts next (schedule.finish start) := by
  simp only [halts_iff_exists_none]
  constructor
  · rintro ⟨n, halted⟩
    have extended : advance next start (n + schedule.steps) = none := by
      rw [advance_append, halted]
      rfl
    rw [Nat.add_comm, advance_append, valid.advance_eq, Option.bind_some] at extended
    exact ⟨n, extended⟩
  · rintro ⟨n, halted⟩
    exact ⟨schedule.steps + n, by rw [advance_append, valid.advance_eq]; exact halted⟩

/-- Transport a property backwards using the individual certified segments. -/
theorem Valid.backward {next : State → Option State} {start : State} {schedule : Schedule State}
    (valid : Valid next start schedule) {P : State → Prop}
    (lift : ∀ {n : Nat} {x y : State}, advance next x n = some y → P y → P x)
    (goal : P (schedule.finish start)) : P start := by
  induction valid with
  | nil => exact goal
  | cons segment _ ih => exact lift segment (ih goal)

end Schedule

end OpenTuring.PartialRun
