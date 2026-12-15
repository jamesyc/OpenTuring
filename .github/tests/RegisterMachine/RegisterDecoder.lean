module
import OpenTuring.RegisterMachine.Decoder.Soundness

set_option warningAsError true in
assert_not_imported OpenTuring.RegisterMachine.ModelArithmetic

namespace RegisterDecoderConsumer

open OpenTuring.RegisterMachine

inductive Label
  | start
  | terminal
  | dead
  deriving DecidableEq

def program : Program Unit Label
  | .start => .inc () .terminal
  | .terminal => .halt
  | .dead => .jmp .dead

example (Payload : Type u) : Type u := DecoderChecks Unit Label Bool Payload

def checks : DecoderChecks Unit Label Bool Nat where
  enter
    | .start => some (false, 7)
    | _ => none
  incrementSelector _ := false
  decrementSelector _ := true
  returnSuccess payload label := payload == 7 && decide (label = .terminal)
  returnZero _ _ := false
  jump _ _ := false
  halt label := decide (label = .terminal)

def live : Label → Bool
  | .dead => false
  | _ => true

example : checks.checkLiveSite program (fun _ => true) .dead = false := rfl

example : checks.checkLiveSite program (fun x => decide (x = .start)) .start = false := rfl

def target : Label → Option Label
  | .start => some .terminal
  | .terminal => none
  | .dead => some .dead

def frame (s : State Unit Label) (c : Label) : Prop := s.pc = c

private theorem sound : checks.Sound target frame := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro s c r next represented checked
      obtain rfl := represented
      cases pc : s.pc <;> simp [checks, DecoderChecks.checkInstruction, pc] at checked
      subst next
      exact ⟨1, .terminal, by decide, rfl, rfl⟩
    · intro s c r zero positive _ checked _
      cases pc : s.pc <;> simp [checks, DecoderChecks.checkInstruction, pc] at checked
    · intro s c r zero positive n _ checked _
      cases pc : s.pc <;> simp [checks, DecoderChecks.checkInstruction, pc] at checked
    · intro s c next _ checked
      simp [checks, DecoderChecks.checkInstruction] at checked
  · intro s c represented checked
    obtain rfl := represented
    have terminal : s.pc = .terminal := by simpa [checks, DecoderChecks.checkInstruction] using checked
    exact ⟨0, s.pc, rfl, by simp [terminal, target]⟩

example :
    OpenTuring.PartialRun.Halts target .start ↔
      OpenTuring.PartialRun.Halts (step program) ⟨.start, fun _ => 0⟩ :=
  (checks.segmentSimulation program live (by intro pc; cases pc <;> rfl) sound).halts_iff
    ⟨rfl, rfl⟩

end RegisterDecoderConsumer
