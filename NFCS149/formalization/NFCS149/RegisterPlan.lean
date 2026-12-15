module

public import NFCS149.RegisterCommand
public import NFCS149.Scheduler
public import OpenTuring.RegisterMachine.CantorStack.CommandPlans

/-! Bind the framed command interpreter to the published register program. -/
@[expose] public section
namespace NFCS149.RegisterPlan

open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.RegisterMachine.CantorStack.CommandPlans
open OpenTuring.Encoding.Pairing OpenTuring.Search.ProofCommands
open NFCS149.RegisterProgram NFCS149.RegisterMacros NFCS149.RegisterCommand

def execution : Execution Register Label where
  program := program
  rows := Commands.rows
  imp := Calculus.E
  gain := Scheduler.gain
  goal := 2
  length_step := Scheduler.length_step
  enter := native 8
  leave := native 0
  command_walk := command_walk
  command_halts := command_halts
  resume s bottom word positive := by
    apply RegisterMode.original
    apply RegisterMode.resume_positive
    change 0 < Cantor.pack (s.stack ++ [bottom]) 0
    rw [Cantor.pack_append]
    exact Cantor.pack_pos s.stack (Cantor.positive_left positive 0)
  refill top parameter bottom word := by
    have positive := (RegisterWord.refill top 0 parameter bottom word).positive_of_ne (by
      intro same
      have labels := congrArg OpenTuring.RegisterMachine.State.pc same
      exact (show label 0 ≠ label 8 from by decide +kernel) labels)
    simpa only [native, input, appendStack, List.nil_append, Cantor.pack_cons, Cantor.pack_nil,
      Nat.add_comm bottom] using positive

abbrev sourcePlan := execution.sourcePlan
abbrev start := execution.start
abbrev finish := execution.finish
abbrev reset := execution.reset

-- These entry points are named in the calibration audits.
theorem plan_walk (s : SourceState) (bottom word : Nat) (positive : 0 < bottom)
    (safe : ¬Commands.SourceHit s (sourcePlan s word).word) :
    Walk program (start s bottom word) (finish s bottom word) :=
  execution.plan_walk s bottom word positive safe

theorem plan_halts (s : SourceState) (bottom word : Nat) (positive : 0 < bottom)
    (hit : Commands.SourceHit s (sourcePlan s word).word) :
    PartialRun.Halts (OpenTuring.RegisterMachine.step program) (start s bottom word) :=
  execution.plan_halts s bottom word positive hit

theorem epoch_walk (s : SourceState) (bottom word : Nat) (positive : 0 < bottom)
    (safe : ¬Commands.SourceHit s (sourcePlan s word).word) :
    ∃ n, 0 < n ∧ PartialRun.advance (OpenTuring.RegisterMachine.step program)
      (start s bottom word) n =
      some (start (reset s word) (bottom + 1) (bottom + (sourcePlan s word).remainder)) :=
  execution.epoch_walk s bottom word positive safe

end NFCS149.RegisterPlan
