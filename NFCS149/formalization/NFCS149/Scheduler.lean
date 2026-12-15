module

public import NFCS149.Commands
public import OpenTuring.Search.CommandPlans

/-! The standard-natural epoch scheduler for the seven-row command language.
Its completeness concerns the actual residual recurrence, rather than an
external enumeration of command words. The register/tape correspondence is
a separate implementation theorem.
-/

@[expose] public section
namespace NFCS149.Scheduler

open OpenTuring.Search.ProofCommands
open NFCS149.Calculus NFCS149.Commands

def gain (rank : Nat) : Nat := 7 * rank + 7

theorem growth (rank : Nat) : rank + 1 ≤ gain rank := by unfold gain; omega

abbrev epoch := epochWord gain

/-- The actual source transition has the stack growth used by the planner. -/
theorem length_step (s : State) (command : Command) :
    (step rows E s command).stack.length = command.nextLength gain s.stack.length := by
  cases command with
  | pop immediate => simp [step, feed, Command.nextLength]
  | compare immediate => simp [step, feed, Command.nextLength]
  | emit immediate rank =>
    rw [emit_stack_length]
    simp only [Command.nextLength, gain, Nat.add_comm]

/-- Every compiled proof word is detected in one of the scheduled epochs. -/
theorem detection_iff :
    Generated 2 ↔ ∃ index, ∀ s : State, SourceHit s (epoch index) := by
  constructor
  · intro derivation
    obtain ⟨word, detects⟩ := source_detection_iff.mp derivation
    exact detects_in_epoch rows E gain growth word detects
  · rintro ⟨index, detects⟩
    exact source_detection_iff.mpr ⟨epoch index, detects⟩

end NFCS149.Scheduler
