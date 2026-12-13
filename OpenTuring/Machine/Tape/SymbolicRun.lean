module
public import OpenTuring.Machine.Tape.Symbolic
@[expose] public section

namespace OpenTuring.Machine.Tape

open OpenTuring.Machine.Packed

/-- The native cost of a successful symbolic operation under a register valuation. -/
def symStepCost (straightRows : List (Nat × Bool)) (carryStates : List Nat)
    (carryTicks v : Nat → Nat) (c : WordConfig) : Nat :=
  match c.front with
  | [] => 0
  | .bit _ :: _ => 1
  | .rep i :: _ =>
    if (c.q, c.right) ∈ straightRows then v i
    else if c.q ∈ carryStates ∧ c.right = false then v i * carryTicks c.q else 1

theorem symStep_run_cost {format : RowFormat} {machine : Machine format}
    {straightRows : List (Nat × Bool)} {carryStates : List Nat} {carryTicks : Nat → Nat}
    (straight : ∀ {q dir}, (q, dir) ∈ straightRows → Slides machine q dir id 1)
    (carry : ∀ {q}, q ∈ carryStates → Slides machine q false (fun rear => 2*rear) (carryTicks q))
    {c t : WordConfig} (ok : symStep machine straightRows carryStates c = some t) (v : Nat → Nat) :
    OpenTuring.PartialRun.advance (step machine) (c.decode v) (symStepCost straightRows carryStates carryTicks v c) = some (t.decode v) := by
  apply symStep_sound_cases (relation := fun a b =>
    OpenTuring.PartialRun.advance (step machine) (a.decode v) (symStepCost straightRows carryStates carryTicks v a) = some (b.decode v))
    _ _ _ _ ok
  · intro q dir rear b rest valid
    simp only [symStepCost, OpenTuring.PartialRun.advance, WordConfig.decode, pack,
      moveBit_sound valid dir rear b rest v, Option.bind_some]
  · intro q dir rear rest i listed
    simpa [symStepCost, listed, WordConfig.decode, pack] using
      slide_many (straight listed) (v i) (pack v rear) (pack v rest)
  · intro q rear rest i notStraight listed
    simpa [symStepCost, notStraight, listed, WordConfig.decode, pack] using
      slide_many (carry listed) (v i) (pack v rear) (pack v rest)
  · intro q dir rear i rest tail notStraight notCarry valid pulled
    have move := moveBit_sound valid dir rear true (.rep i :: tail) v
    have frontEq : pack v (.rep i :: rest) = 2 * pack v (.rep i :: tail) + 1 := by
      simp only [pack, takeOne_sound pulled v, ones_push]
    simp only [symStepCost, ite_eq_right notStraight, ite_eq_right notCarry, WordConfig.decode, frontEq, OpenTuring.PartialRun.advance]
    simp only [Bool.toNat_true] at move
    rw [move]
    rfl

theorem symStep_sound {format : RowFormat} {machine : Machine format}
    {straightRows : List (Nat × Bool)} {carryStates : List Nat} {carryTicks : Nat → Nat}
    (straight : ∀ {q dir}, (q, dir) ∈ straightRows → Slides machine q dir id 1)
    (carry : ∀ {q}, q ∈ carryStates → Slides machine q false (fun rear => 2*rear) (carryTicks q))
    {c t : WordConfig} (ok : symStep machine straightRows carryStates c = some t) :
    Realizes machine c t := fun v => ⟨_, symStep_run_cost straight carry ok v⟩

end OpenTuring.Machine.Tape
