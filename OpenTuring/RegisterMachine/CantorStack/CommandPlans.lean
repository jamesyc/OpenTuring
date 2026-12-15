module

public import OpenTuring.Search.CommandPlans.Framing
public import OpenTuring.RegisterMachine.Macros.Termination
public import OpenTuring.Search.GuardedEpoch

/-! A native interpreter for framed proof-command plans. A client proves one
command step, the pop observation, and the two returns from the post-command
state. The finite plan and the residual-cursor epoch then share one proof. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.CantorStack.CommandPlans

open OpenTuring.RegisterMachine.Macros OpenTuring.Search
open OpenTuring.Search.ProofCommands OpenTuring.Machine.Simulation

def input (parameter : Nat) : ProofCommands.State := ⟨0, [], 0, parameter⟩

/-- The native endpoints are before command dispatch and after a command,
respectively. Programs choose their own registers and concrete entry labels. -/
structure Execution (Reg : Type u) (Label : Type v) [DecidableEq Reg] where
  program : Program Reg Label
  rows : Rows
  imp : Nat → Nat → Nat
  gain : Nat → Nat
  goal : Nat
  length_step : ∀ s command, (ProofCommands.step rows imp s command).stack.length =
    command.nextLength gain s.stack.length
  enter : ProofCommands.State → Nat → State Reg Label
  leave : ProofCommands.State → Nat → State Reg Label
  command_walk : ∀ s command word,
    (∀ immediate, command = .pop immediate → s.cache ≠ goal) →
      Walk program (enter s (command.encode word)) (leave (ProofCommands.step rows imp s command) word)
  command_halts : ∀ s immediate word, s.cache = goal →
    PartialRun.Halts (RegisterMachine.step program) (enter s ((Command.pop immediate).encode word))
  resume : ∀ s bottom word, 0 < bottom →
    Walk program (leave (appendStack s [bottom]) word) (enter (appendStack s [bottom]) word)
  refill : ∀ top parameter bottom word, ∃ n, 0 < n ∧
    PartialRun.advance (RegisterMachine.step program) (leave ⟨top, [], bottom, parameter⟩ word) n =
      some (enter (appendStack (input parameter) [bottom + 1]) (bottom + word))

namespace Execution

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg] (exec : Execution Reg Label)

abbrev sourceStep := ProofCommands.step exec.rows exec.imp
abbrev sourceRun := ProofCommands.run exec.rows exec.imp
abbrev hits := Hit exec.rows exec.imp exec.goal
abbrev sourcePlan (s : ProofCommands.State) (word : Nat) := plan exec.gain s.stack.length word

def start (s : ProofCommands.State) (bottom word : Nat) := exec.enter (appendStack s [bottom]) word

def finish (s : ProofCommands.State) (bottom word : Nat) :=
  exec.leave (exec.sourceRun (appendStack s [bottom]) (exec.sourcePlan s word).word)
    (exec.sourcePlan s word).remainder

theorem command_continue (s : ProofCommands.State) (bottom : Nat) (positive : 0 < bottom)
    (command : Command) (word : Nat) (continues : command.stops s.stack.length = false)
    (safe : ∀ immediate, command = .pop immediate → s.cache ≠ exec.goal) :
    Walk exec.program (exec.start s bottom (command.encode word))
      (exec.start (exec.sourceStep s command) bottom word) := by
  have front := exec.command_walk (appendStack s [bottom]) command word safe
  rw [appendStack_step exec.rows exec.imp s [bottom] command continues] at front
  exact front.trans (exec.resume (exec.sourceStep s command) bottom word positive)

theorem zero_walk (s : ProofCommands.State) (bottom : Nat) (positive : 0 < bottom)
    (safe : ¬exec.hits s (pops (s.stack.length + 1))) :
    Walk exec.program (exec.start s bottom 0)
      (exec.leave (exec.sourceRun (appendStack s [bottom]) (pops (s.stack.length + 1))) 0) := by
  rcases s with ⟨top, values, cache, parameter⟩
  induction values generalizing cache with
  | nil =>
      have clean : cache ≠ exec.goal := by
        intro observed
        exact safe ⟨[], [], 0, rfl, observed⟩
      exact exec.command_walk (appendStack ⟨top, [], cache, parameter⟩ [bottom]) (.pop 0) 0
        (fun _ _ => clean)
  | cons head tail ih =>
      rw [show pops ((head :: tail).length + 1) = .pop 0 :: pops (tail.length + 1) from rfl] at safe ⊢
      have clean := (not_hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mp safe
      have front := exec.command_continue ⟨top, head :: tail, cache, parameter⟩ bottom positive (.pop 0) 0 rfl clean.1
      exact front.trans (ih head clean.2)

/-- Every non-detecting finite plan runs to its exact residual word and source
result; the native endpoint is before refill or the next stack test. -/
theorem plan_walk (s : ProofCommands.State) (bottom word : Nat) (positive : 0 < bottom)
    (safe : ¬exec.hits s (exec.sourcePlan s word).word) :
    Walk exec.program (exec.start s bottom word) (exec.finish s bottom word) := by
  induction word using Nat.strongRecOn generalizing s with
  | ind word ih =>
      by_cases zero : word = 0
      · subst word
        simpa only [sourcePlan, plan_zero, finish] using exec.zero_walk s bottom positive (by simpa only [sourcePlan, plan_zero] using safe)
      · have planned := plan_nonzero exec.gain s.stack.length zero
        by_cases stop : (decodeCommand word).stops s.stack.length = true
        · simp only [stop, ite_true] at planned
          have safe' : ¬exec.hits s [decodeCommand word] := by
            simpa only [sourcePlan, planned] using safe
          have clean := (not_hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mp safe'
          have front := exec.command_walk (appendStack s [bottom]) (decodeCommand word) (unread word) clean.1
          simpa only [start, finish, sourcePlan, planned, encode_decode, sourceRun,
            OpenTuring.Search.ProofCommands.run] using front
        · have continues : (decodeCommand word).stops s.stack.length = false := Bool.eq_false_iff.mpr stop
          simp only [continues, Bool.false_eq_true, ite_false] at planned
          have safe' : ¬exec.hits s (decodeCommand word ::
              (plan exec.gain ((decodeCommand word).nextLength exec.gain s.stack.length) (unread word)).word) := by
            simpa only [sourcePlan, planned] using safe
          have clean := (not_hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mp safe'
          have front := exec.command_continue s bottom positive (decodeCommand word) (unread word) continues clean.1
          have back := ih (unread word) (unread_lt (Nat.pos_of_ne_zero zero)) (exec.sourceStep s (decodeCommand word))
            (by simpa only [sourcePlan, sourceStep, exec.length_step] using clean.2)
          have complete := front.trans back
          simpa only [start, finish, sourcePlan, planned, encode_decode, sourceRun,
            OpenTuring.Search.ProofCommands.run, sourceStep,
            appendStack_step exec.rows exec.imp s [bottom] _ continues,
            exec.length_step] using complete

theorem zero_halts (s : ProofCommands.State) (bottom : Nat) (positive : 0 < bottom)
    (hit : exec.hits s (pops (s.stack.length + 1))) :
    PartialRun.Halts (OpenTuring.RegisterMachine.step exec.program) (exec.start s bottom 0) := by
  rcases s with ⟨top, values, cache, parameter⟩
  induction values generalizing cache with
  | nil =>
      rw [show pops (([] : List Nat).length + 1) = [.pop 0] from rfl,
        hits, hit_cons_iff] at hit
      rcases hit with ⟨immediate, _, observed⟩ | impossible
      · exact exec.command_halts (appendStack ⟨top, [], cache, parameter⟩ [bottom]) 0 0 observed
      · exact (not_hit_nil exec.rows exec.imp exec.goal _ impossible).elim
  | cons head tail ih =>
      rw [show pops ((head :: tail).length + 1) = .pop 0 :: pops (tail.length + 1) from rfl,
        hits, hit_cons_iff] at hit
      by_cases observed : cache = exec.goal
      · exact exec.command_halts (appendStack ⟨top, head :: tail, cache, parameter⟩ [bottom]) 0 0 observed
      · have tailHit : exec.hits ⟨top, tail, head, parameter⟩ (pops (tail.length + 1)) := by
          rcases hit with ⟨_, _, bad⟩ | rest
          · exact (observed bad).elim
          · exact rest
        have front := exec.command_continue ⟨top, head :: tail, cache, parameter⟩ bottom positive (.pop 0) 0 rfl
          (fun _ _ => observed)
        exact front.halts_iff.mpr (ih head tailHit)

private theorem observed_halts (s : ProofCommands.State) (bottom word : Nat)
    (observes : ∃ immediate, decodeCommand word = .pop immediate ∧ s.cache = exec.goal) :
    PartialRun.Halts (OpenTuring.RegisterMachine.step exec.program) (exec.start s bottom word) := by
  obtain ⟨immediate, command, observed⟩ := observes
  have code := encode_decode word
  rw [command] at code
  have halting := exec.command_halts (appendStack s [bottom]) immediate (unread word) observed
  simpa only [start, code] using halting

/-- Every source observation in the planned finite word reaches the actual
native exec.program halt, including observations in the terminal zero-word drain. -/
theorem plan_halts (s : ProofCommands.State) (bottom word : Nat) (positive : 0 < bottom)
    (hit : exec.hits s (exec.sourcePlan s word).word) :
    PartialRun.Halts (OpenTuring.RegisterMachine.step exec.program) (exec.start s bottom word) := by
  classical
  induction word using Nat.strongRecOn generalizing s with
  | ind word ih =>
      by_cases zero : word = 0
      · subst word
        exact exec.zero_halts s bottom positive (by simpa only [sourcePlan, plan_zero] using hit)
      · have planned := plan_nonzero exec.gain s.stack.length zero
        by_cases observes : ∃ immediate, decodeCommand word = .pop immediate ∧ s.cache = exec.goal
        · exact exec.observed_halts s bottom word observes
        · have clean : ∀ immediate, decodeCommand word = .pop immediate → s.cache ≠ exec.goal :=
            fun immediate same observed => observes ⟨immediate, same, observed⟩
          by_cases stop : (decodeCommand word).stops s.stack.length = true
          · simp only [stop, ite_true] at planned
            have hit' : exec.hits s [decodeCommand word] := by
              simpa only [sourcePlan, planned] using hit
            rcases (hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mp hit' with bad | impossible
            · exact (observes bad).elim
            · exact (not_hit_nil exec.rows exec.imp exec.goal _ impossible).elim
          · have continues : (decodeCommand word).stops s.stack.length = false := Bool.eq_false_iff.mpr stop
            simp only [continues, Bool.false_eq_true, ite_false] at planned
            have hit' : exec.hits s (decodeCommand word ::
                (plan exec.gain ((decodeCommand word).nextLength exec.gain s.stack.length) (unread word)).word) := by
              simpa only [sourcePlan, planned] using hit
            have tailHit := ((hit_cons_iff exec.rows exec.imp exec.goal _ _ _).mp hit').resolve_left observes
            have nextHalts := ih (unread word) (unread_lt (Nat.pos_of_ne_zero zero)) (exec.sourceStep s (decodeCommand word))
              (by simpa only [sourcePlan, sourceStep, exec.length_step] using tailHit)
            have front := exec.command_continue s bottom positive (decodeCommand word) (unread word) continues clean
            have halting := front.halts_iff.mpr nextHalts
            simpa only [encode_decode] using halting

/-- Source state reset at refill; the accumulated parameter is retained. -/
def reset (s : ProofCommands.State) (word : Nat) : ProofCommands.State :=
  input (exec.sourceRun s (exec.sourcePlan s word).word).parameter


theorem refill_plan (s : ProofCommands.State) (bottom word : Nat) :
    ∃ n, 0 < n ∧ PartialRun.advance (RegisterMachine.step exec.program)
      (exec.finish s bottom word) n =
      some (exec.start (exec.reset s word) (bottom + 1) (bottom + (exec.sourcePlan s word).remainder)) := by
  have exhausted := plan_exhausts exec.rows exec.imp exec.gain exec.length_step s bottom word
  unfold finish sourceRun sourcePlan
  rw [exhausted.1]
  exact exec.refill _ _ _ _

/-- A successful plan and refill advance by a positive number of native steps. -/
theorem epoch_walk (s : ProofCommands.State) (bottom word : Nat) (positive : 0 < bottom)
    (safe : ¬exec.hits s (exec.sourcePlan s word).word) :
    ∃ n, 0 < n ∧ PartialRun.advance (RegisterMachine.step exec.program)
      (exec.start s bottom word) n =
      some (exec.start (exec.reset s word) (bottom + 1) (bottom + (exec.sourcePlan s word).remainder)) := by
  obtain ⟨first, front⟩ := exec.plan_walk s bottom word positive safe
  obtain ⟨last, positiveRun, tail⟩ := exec.refill_plan s bottom word
  exact ⟨first + last, by omega, PartialRun.advance_join front tail⟩

end Execution

/-- One ordinary epoch, before processing its residual cursor. -/
structure Epoch where
  index : Nat
  parameter : Nat
  deriving DecidableEq

namespace Execution

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg] (exec : Execution Reg Label)

def residual (word : Nat) : Nat := (plan exec.gain 0 word).remainder

def code (index : Nat) : Nat := CantorEpochs.cursor exec.residual index

def found (e : Epoch) : Prop := exec.hits (input e.parameter) (epochWord exec.gain e.index)

def following (e : Epoch) : Epoch :=
  ⟨e.index + 1, (exec.sourceRun (input e.parameter) (epochWord exec.gain e.index)).parameter⟩

noncomputable def next := GuardedEpoch.next exec.found exec.following

def native (e : Epoch) : State Reg Label :=
  exec.start (input e.parameter) (e.index + 3) (exec.code e.index)

/-- The physical scheduler realizes the entire residual recurrence, with
the full native store at each epoch boundary. -/
theorem simulation : SegmentSimulation exec.next (RegisterMachine.step exec.program)
    (fun e c => c = exec.native e) := by
  refine GuardedEpoch.simulation exec.found exec.following exec.native ?_ ?_
  · intro e hit
    exact exec.plan_halts (input e.parameter) (e.index + 3) (exec.code e.index) (by omega) hit
  · intro e safe
    obtain ⟨n, positive, run⟩ := exec.epoch_walk (input e.parameter) (e.index + 3)
      (exec.code e.index) (by omega) safe
    refine ⟨n, positive, ?_⟩
    have word_eq : exec.code (e.index + 1) = e.index + 3 +
        (exec.sourcePlan (input e.parameter) (exec.code e.index)).remainder := rfl
    have bottom_eq : e.index + 1 + 3 = (e.index + 3) + 1 := by omega
    change PartialRun.advance (RegisterMachine.step exec.program)
      (exec.start (input e.parameter) (e.index + 3) (exec.code e.index)) n =
      some (exec.start (input (exec.following e).parameter) (e.index + 1 + 3) (exec.code (e.index + 1)))
    rw [word_eq, bottom_eq]
    exact run

theorem scheduler_halts_iff {P : Prop}
    (sound : ∀ e, exec.found e → P)
    (complete : P → ∃ index, ∀ parameter, exec.found ⟨index, parameter⟩) :
    PartialRun.Halts exec.next ⟨0, 0⟩ ↔ P := by
  refine GuardedEpoch.halts_iff exec.found exec.following Epoch.index ⟨0, 0⟩ rfl (fun _ => rfl) sound ?_
  intro p
  obtain ⟨index, detects⟩ := complete p
  refine ⟨index, ?_⟩
  rintro ⟨i, parameter⟩ (rfl : i = index)
  exact detects parameter

theorem native_halts_iff {P : Prop}
    (sound : ∀ e, exec.found e → P)
    (complete : P → ∃ index, ∀ parameter, exec.found ⟨index, parameter⟩) :
    PartialRun.Halts (RegisterMachine.step exec.program) (exec.native ⟨0, 0⟩) ↔ P :=
  (exec.simulation.halts_iff rfl).trans (exec.scheduler_halts_iff sound complete)

end Execution
end OpenTuring.RegisterMachine.CantorStack.CommandPlans
