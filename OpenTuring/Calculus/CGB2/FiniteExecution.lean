/-
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see retained notice.
-/
module
public import OpenTuring.Calculus.CGB2.Interpreter

/-! Execution of external finite command lists. This module is independent of
native arithmetic and internally coded traces with model-valued lengths. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2

variable {Value : Type u}

def runCommands (ops : Operations Value) (axioms : AxiomPrefix Value) :
    List (Command Value) → Memory Value → Option (Memory Value)
  | [], m => some m
  | cmd :: rest, m =>
    (stepCommand ops axioms cmd m).bind (runCommands ops axioms rest)

theorem runCommands_append (ops : Operations Value) (axioms : AxiomPrefix Value)
    (a b : List (Command Value)) (m : Memory Value) :
    runCommands ops axioms (a ++ b) m =
      (runCommands ops axioms a m).bind (runCommands ops axioms b) := by
  induction a generalizing m with
  | nil => rfl
  | cons cmd a ih =>
    simp only [List.cons_append, runCommands]
    cases stepCommand ops axioms cmd m with
    | none => rfl
    | some out => exact ih out

/-- The finite word either reaches its requested final memory or halts earlier.
The disjunction deliberately does not assert that every command executes. -/
def RunsToOrHalts (ops : Operations Value) (axioms : AxiomPrefix Value)
    (commands : List (Command Value)) (start finish : Memory Value) : Prop :=
  runCommands ops axioms commands start = none ∨
    runCommands ops axioms commands start = some finish

variable {ops : Operations Value} {axioms : AxiomPrefix Value}

theorem RunsToOrHalts.nil (m : Memory Value) : RunsToOrHalts ops axioms [] m m := Or.inr rfl

theorem RunsToOrHalts.append {a b : List (Command Value)} {x y z : Memory Value}
    (first : RunsToOrHalts ops axioms a x y) (second : RunsToOrHalts ops axioms b y z) :
    RunsToOrHalts ops axioms (a ++ b) x z := by
  rw [RunsToOrHalts, runCommands_append]
  rcases first with stopped | ran
  · rw [stopped]; exact Or.inl rfl
  · rw [ran]; exact second

theorem RunsToOrHalts.cons {cmd : Command Value} {cs : List (Command Value)} {x y z : Memory Value}
    (step : stepCommand ops axioms cmd x = some y)
    (rest : RunsToOrHalts ops axioms cs y z) : RunsToOrHalts ops axioms (cmd :: cs) x z := by
  simpa [RunsToOrHalts, runCommands, step] using rest

end OpenTuring.Calculus.CGB2
