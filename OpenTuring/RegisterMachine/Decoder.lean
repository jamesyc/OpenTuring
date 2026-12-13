module

public import OpenTuring.RegisterMachine.Basic

/-! Check a bounded physical decoder against a register program by supplying
its gate and return computations. -/

@[expose] public section

namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v} {Q : Type w} {Payload : Type x}

/-- Computations used to identify the kind and successors of a decoder site. -/
structure DecoderChecks (Reg : Type u) (Label : Type v) (Q : Type w) (Payload : Type x) where
  enter : Label → Option (Q × Payload)
  incrementSelector : Reg → Q
  decrementSelector : Reg → Q
  returnSuccess : Payload → Label → Bool
  returnZero : Payload → Label → Bool
  jump : Label → Label → Bool
  halt : Label → Bool

def DecoderChecks.checkInstruction [DecidableEq Q] (d : DecoderChecks Reg Label Q Payload)
    (pc : Label) : Instruction Reg Label → Bool
  | .inc reg next =>
    match d.enter pc with
    | some (q, tape) => decide (q = d.incrementSelector reg) && d.returnSuccess tape next
    | none => false
  | .decNZ reg zero positive =>
    match d.enter pc with
    | some (q, tape) =>
      decide (q = d.decrementSelector reg) && d.returnZero tape zero &&
        d.returnSuccess tape positive
    | none => false
  | .jmp next => d.jump pc next
  | .halt => d.halt pc

/-- All successors of this instruction still belong to the checked sites. -/
def successorsLive (live : Label → Bool) : Instruction Reg Label → Bool
  | .inc _ next | .jmp next => live next
  | .decNZ _ zero positive => live zero && live positive
  | .halt => true

/-- All explicit destinations of an instruction satisfy a control-label predicate. -/
def SuccessorsSatisfy (valid : Label → Prop) : Instruction Reg Label → Prop
  | .inc _ next | .jmp next => valid next
  | .decNZ _ zero positive => valid zero ∧ valid positive
  | .halt => True

theorem step_preserves_scope [DecidableEq Reg] (program : Program Reg Label)
    (valid : Label → Prop) {s t : State Reg Label}
    (scope : SuccessorsSatisfy valid (program s.pc)) (next : step program s = some t) :
    valid t.pc := by
  cases h : program s.pc with
  | inc reg target | jmp target =>
    simp only [step, h, Option.some.injEq] at next
    cases next
    simpa [SuccessorsSatisfy, h] using scope
  | decNZ reg zero positive =>
    simp only [h, SuccessorsSatisfy] at scope
    cases hv : s.regs reg <;> simp only [step, h, hv, Option.some.injEq] at next <;> cases next
    · exact scope.1
    · exact scope.2
  | halt => simp [step, h] at next

theorem successorsLive_iff (live : Label → Bool) (instr : Instruction Reg Label) :
    successorsLive live instr = true ↔ SuccessorsSatisfy (fun lbl => live lbl = true) instr := by
  cases instr <;> simp [successorsLive, SuccessorsSatisfy]

theorem step_preserves_live [DecidableEq Reg] (program : Program Reg Label)
    (live : Label → Bool) {s t : State Reg Label}
    (valid : successorsLive live (program s.pc) = true) (next : step program s = some t) :
    live t.pc = true :=
  step_preserves_scope program _ ((successorsLive_iff live _).mp valid) next

/-- Check the physical site and its outgoing edges if it belongs to the live set. -/
def DecoderChecks.checkLiveSite [DecidableEq Q] (d : DecoderChecks Reg Label Q Payload)
    (program : Program Reg Label) (live : Label → Bool) (pc : Label) : Bool :=
  if live pc then successorsLive live (program pc) && d.checkInstruction pc (program pc) else true

end OpenTuring.RegisterMachine
