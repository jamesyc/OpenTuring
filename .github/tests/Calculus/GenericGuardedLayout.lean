module
import OpenTuring.Calculus.GuardedEquations.Search.TrialOutput
import OpenTuring.Calculus.GuardedEquations.Search.TrieSelection

open OpenTuring (Store)

namespace GenericGuardedLayout
open OpenTuring.Compiler OpenTuring.Equational.SearchProgram

/-- The reusable source algorithm also accepts an infinite register domain. -/
inductive Register where
  | role : RegisterRole → Register
  | client : Nat → Register
  deriving DecidableEq

instance : RegisterLayout Register where
  register := Register.role
  injective := Register.role.inj

example (n : Nat) : Unassigned (Register.client n) := by
  intro role same
  cases same

example (s : Store Nat Register) (n : Nat) :
    instructionEffect (.literal ⟨0, 0⟩) s (.client n) = s (.client n) :=
  instruction_frame _ s _ (by intro role same; cases same)

example (s : Store Nat Register) (scratch : Scratch s) (frame : ClearedFrame s) :
    Source.LineRuns output s (gateStore (s np) (s pl) (finalMark s) (s tmp)) :=
  run_output s scratch frame

-- The caller selects the register domain; the algorithm has no Fin default.
example : Program Register := main

end GenericGuardedLayout
