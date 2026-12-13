module

public import OpenTuring.Machine.Simulation
public import Mathlib.Logic.Relation

/-! Fair enumeration of finite chains over an arbitrary candidate type. Failure
is `none`, independently of the candidate domain; goals are caller predicates.
The current and fresh initial candidate are inspected before a new trial. -/

@[expose] public section

namespace OpenTuring.Search.Scheduler

universe u

structure State (Candidate : Type u) where
  index : Nat
  pending : Nat
  incumbent : Option Candidate

variable {Candidate : Type u}

def State.initial (initial : Candidate) : State Candidate := ⟨0, 0, some initial⟩

def State.begin (s : State Candidate) (initial : Candidate) : State Candidate :=
  if s.pending = 0 then ⟨s.index + 1, s.index, some initial⟩
  else ⟨s.index, s.pending - 1, s.incumbent⟩

/-- Failed branches do not supply an arbitrary candidate to the next trial. -/
def evaluate (trial : Nat → Candidate → Option Candidate × Nat)
    (input : Nat) : Option Candidate → Option Candidate × Nat
  | none => (none, 0)
  | some old => trial input old

def found (goal : Candidate → Bool) : Option Candidate → Bool
  | none => false
  | some candidate => goal candidate

theorem found_iff (goal : Candidate → Bool) (candidate : Option Candidate) :
    found goal candidate = true ↔ ∃ value, candidate = some value ∧ goal value = true := by
  cases candidate <;> simp [found]

def State.winning (s : State Candidate) (initial : Candidate) (goal : Candidate → Bool) : Bool :=
  found goal s.incumbent || found goal (s.begin initial).incumbent

def next (initial : Candidate) (goal : Candidate → Bool)
    (trial : Nat → Candidate → Option Candidate × Nat) (s : State Candidate) : Option (State Candidate) :=
  if s.winning initial goal then none else
    let b := s.begin initial
    let result := evaluate trial b.pending b.incumbent
    some ⟨b.index, result.2, result.1⟩

open OpenTuring.Machine.Simulation (Terminates)
open Relation (ReflTransGen)

variable {initial target : Candidate} {goal : Candidate → Bool} {step : Candidate → Candidate → Prop}
variable {trial : Nat → Candidate → Option Candidate × Nat}

/-- Every retained candidate has a valid finite derivation from the initial one. -/
def Valid (step : Candidate → Candidate → Prop) (initial : Candidate) (s : State Candidate) : Prop :=
  ∀ value, s.incumbent = some value → ReflTransGen step initial value

private theorem valid_begin {s : State Candidate} (valid : Valid step initial s) :
    Valid step initial (s.begin initial) := by
  intro value current
  unfold State.begin at current
  split at current
  · cases Option.some.inj current
    exact .refl
  · exact valid value current

private theorem valid_marker
    (sound : ∀ old input proposal, (trial input old).1 = some proposal → step old proposal)
    {s : State Candidate} (valid : Valid step initial s) :
    Valid step initial
      ⟨(s.begin initial).index, (evaluate trial (s.begin initial).pending (s.begin initial).incumbent).2,
        (evaluate trial (s.begin initial).pending (s.begin initial).incumbent).1⟩ := by
  intro proposal result
  cases old : (s.begin initial).incumbent with
  | none => simp [old, evaluate] at result
  | some value =>
    exact (valid_begin valid value old).tail (sound value _ proposal (by simpa [old, evaluate] using result))

private theorem winning_sound {s : State Candidate} (valid : Valid step initial s)
    (hit : s.winning initial goal = true) :
    ∃ target, ReflTransGen step initial target ∧ goal target = true := by
  have alternatives : found goal s.incumbent = true ∨ found goal (s.begin initial).incumbent = true := by
    cases current : found goal s.incumbent <;>
      cases fresh : found goal (s.begin initial).incumbent <;> simp_all [State.winning]
  rcases alternatives with current | fresh
  · obtain ⟨value, same, satisfies⟩ := (found_iff goal _).mp current
    exact ⟨value, valid value same, satisfies⟩
  · obtain ⟨value, same, satisfies⟩ := (found_iff goal _).mp fresh
    exact ⟨value, valid_begin valid value same, satisfies⟩

theorem termination_sound
    (sound : ∀ old input proposal, (trial input old).1 = some proposal → step old proposal)
    {s : State Candidate} (valid : Valid step initial s)
    (halt : Terminates (next initial goal trial) s) :
    ∃ target, ReflTransGen step initial target ∧ goal target = true := by
  induction halt with
  | stop stopped =>
    unfold next at stopped
    split at stopped
    · exact winning_sound valid (by assumption)
    · contradiction
  | advance moved _ ih =>
    unfold next at moved
    split at moved
    · contradiction
    · cases moved
      exact ih (valid_marker sound valid)

private theorem evaluate_bounded
    (bounded : ∀ old input, (trial input old).2 ≤ input) (old : Option Candidate) (input : Nat) :
    (evaluate trial input old).2 ≤ input := by
  cases old with
  | none => exact Nat.zero_le _
  | some value => exact bounded value input

/-- The outer queue reaches every fresh proof number unless a goal was already found. -/
private theorem seek (bounded : ∀ old input, (trial input old).2 ≤ input)
    (indexTarget : Nat) (s : State Candidate) (bound : s.index ≤ indexTarget)
    (finish : ∀ a : State Candidate, a.index = indexTarget → a.pending = 0 →
      Terminates (next initial goal trial) a) : Terminates (next initial goal trial) s := by
  induction size : (indexTarget-s.index)*(indexTarget+1)+s.pending using Nat.strongRecOn generalizing s with
  | ind measure ih =>
    by_cases arrived : s.index = indexTarget ∧ s.pending = 0
    · exact finish s arrived.1 arrived.2
    · by_cases hit : s.winning initial goal = true
      · exact .stop (by simp [next, hit])
      · let mark := evaluate trial (s.begin initial).pending (s.begin initial).incumbent
        let after : State Candidate := ⟨(s.begin initial).index, mark.2, mark.1⟩
        have moved : next initial goal trial s = some after := by simp [next, hit, after, mark]
        have limit : mark.2 ≤ (s.begin initial).pending := evaluate_bounded bounded _ _
        have less : after.index ≤ indexTarget ∧ (indexTarget-after.index)*(indexTarget+1)+after.pending < measure := by
          by_cases empty : s.pending = 0
          · have before : s.index < indexTarget := by omega
            have sub : indexTarget-s.index = indexTarget-(s.index+1)+1 := by omega
            have permitted : mark.2 ≤ s.index := by simpa [State.begin, empty] using limit
            have eq : measure = (indexTarget-(s.index+1))*(indexTarget+1)+(indexTarget+1) := by
              rw [← size, sub, Nat.add_mul, Nat.one_mul, empty, Nat.add_zero]
            simp only [after, State.begin, empty, ↓reduceIte, eq]
            exact ⟨by omega, by omega⟩
          · have permitted : mark.2 ≤ s.pending-1 := by simpa [State.begin, empty] using limit
            simp only [after, State.begin, empty, ↓reduceIte]
            exact ⟨bound, by omega⟩
        exact .advance moved (ih _ less.2 after less.1 rfl)

private theorem encode_chain (targetGoal : goal target = true)
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (some proposal, tail))
    {old : Candidate} (chain : ReflTransGen step old target) :
    old = target ∨ ∃ input, ∀ s : State Candidate,
      (s.begin initial).incumbent = some old → (s.begin initial).pending = input →
      Terminates (next initial goal trial) s := by
  refine ReflTransGen.head_induction_on chain (Or.inl rfl) ?_
  intro old proposal edge _ ih
  rcases ih with rfl | ⟨following, rest⟩
  · obtain ⟨code, run⟩ := complete edge 0
    refine Or.inr ⟨code, fun s current input => ?_⟩
    by_cases hit : s.winning initial goal = true
    · exact .stop (by simp [next, hit])
    · let after : State Candidate := ⟨(s.begin initial).index, 0, some proposal⟩
      refine .advance (t := after) (by simp [next, hit, current, input, evaluate, run, after]) (.stop ?_)
      simp [next, State.winning, found, after, targetGoal]
  · obtain ⟨code, run⟩ := complete edge (following+1)
    refine Or.inr ⟨code, fun s current input => ?_⟩
    by_cases hit : s.winning initial goal = true
    · exact .stop (by simp [next, hit])
    · let after : State Candidate := ⟨(s.begin initial).index, following+1, some proposal⟩
      exact .advance (t := after)
        (by simp [next, hit, current, input, evaluate, run, after])
        (rest after (by simp [State.begin, after]) (by simp [State.begin, after]))

/-- The reflexive case is included: an initial goal halts before any trial. -/
theorem initial_goal (satisfies : goal initial = true) :
    next initial goal trial (State.initial initial) = none := by
  simp [next, State.winning, State.initial, found, satisfies]

theorem termination_complete
    (bounded : ∀ old input, (trial input old).2 ≤ input)
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (some proposal, tail))
    (chain : ReflTransGen step initial target) (targetGoal : goal target = true) :
    Terminates (next initial goal trial) (State.initial initial) := by
  by_cases initialGoal : goal initial = true
  · exact .stop (initial_goal initialGoal)
  · obtain equality | ⟨input, run⟩ := encode_chain (step := step) (initial := initial) targetGoal complete chain
    · exact (initialGoal (by simpa only [equality] using targetGoal)).elim
    · apply seek bounded input _ (Nat.zero_le input)
      intro s index empty
      apply run s
      · simp [State.begin, empty]
      · simp [State.begin, empty, index]

/-- Fair search halts precisely when a reachable candidate satisfies the caller's
goal. No candidate value is reserved, and no distinctness or nonzero hypothesis
is required for the initial value or a successful result. -/
theorem terminates_iff
    (bounded : ∀ old input, (trial input old).2 ≤ input)
    (sound : ∀ old input proposal, (trial input old).1 = some proposal → step old proposal)
    (complete : ∀ {old proposal}, step old proposal → ∀ tail,
      ∃ input, trial input old = (some proposal, tail)) :
    Terminates (next initial goal trial) (State.initial initial) ↔
      ∃ target, ReflTransGen step initial target ∧ goal target = true := by
  constructor
  · apply termination_sound sound
    intro value same
    cases Option.some.inj same
    exact .refl
  · rintro ⟨target, chain, targetGoal⟩
    exact termination_complete (step := step) bounded complete chain targetGoal

end OpenTuring.Search.Scheduler
