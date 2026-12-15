module

public import OpenTuring.RegisterMachine.Basic

/-! Cut a register program before any operation selecting a forbidden register.
The resulting program is useful for partial tape representations and staged
initialization. Guards remove transitions and never invent new ones. -/
@[expose] public section
namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v}

/-- Stop before inspecting or changing a register rejected by the guard. -/
def Instruction.guardRegisters (allowed : Reg → Bool) : Instruction Reg Label → Instruction Reg Label
  | op@(.inc register _) | op@(.decNZ register _ _) => if allowed register then op else .halt
  | op => op

def Program.guardRegisters (program : Program Reg Label) (allowed : Reg → Bool) : Program Reg Label :=
  fun pc => (program pc).guardRegisters allowed

@[simp] theorem Instruction.guardRegisters_eq_inc (allowed : Reg → Bool)
    (op : Instruction Reg Label) (r : Reg) (next : Label) (yes : allowed r = true) :
    op.guardRegisters allowed = .inc r next ↔ op = .inc r next := by
  cases op with
  | inc other next' =>
      cases h : allowed other with
      | true => simp only [guardRegisters, h, ite_true]
      | false =>
          simp only [guardRegisters, h, Bool.false_eq_true, ite_false]
          constructor
          · intro contradiction; cases contradiction
          · intro eq; cases eq; rw [h] at yes; contradiction
  | decNZ other zero positive =>
      cases h : allowed other <;> simp [guardRegisters, h]
  | jmp next' => simp [guardRegisters]
  | halt => simp [guardRegisters]

@[simp] theorem Instruction.guardRegisters_eq_decNZ (allowed : Reg → Bool)
    (op : Instruction Reg Label) (r : Reg) (zero positive : Label) (yes : allowed r = true) :
    op.guardRegisters allowed = .decNZ r zero positive ↔ op = .decNZ r zero positive := by
  cases op with
  | decNZ other zero' positive' =>
      cases h : allowed other with
      | true => simp only [guardRegisters, h, ite_true]
      | false =>
          simp only [guardRegisters, h, Bool.false_eq_true, ite_false]
          constructor
          · intro contradiction; cases contradiction
          · intro eq; cases eq; rw [h] at yes; contradiction
  | inc other next => cases h : allowed other <;> simp [guardRegisters, h]
  | jmp next => simp [guardRegisters]
  | halt => simp [guardRegisters]

/-- A guard constrains only the register selected by an instruction. -/
def Instruction.UsesOnly (allowed : Reg → Bool) : Instruction Reg Label → Prop
  | .inc r _ | .decNZ r _ _ => allowed r = true
  | _ => True

variable [DecidableEq Reg]

/-- Every defined guarded step both preserves the instruction and certifies
its selector. This is the site obligation for a partial decoder. -/
theorem checked_guardRegisters {program : Program Reg Label} {allowed : Reg → Bool}
    {before after : State Reg Label}
    (transition : step (program.guardRegisters allowed) before = some after) :
    program before.pc = program.guardRegisters allowed before.pc ∧
      (program.guardRegisters allowed before.pc).UsesOnly allowed := by
  cases row : program before.pc with
  | inc r _ | decNZ r _ _ =>
      cases selected : allowed r with
      | false => simp [step, Program.guardRegisters, row, Instruction.guardRegisters, selected] at transition
      | true => simp [Program.guardRegisters, row, Instruction.guardRegisters, Instruction.UsesOnly, selected]
  | jmp _ => simp [Program.guardRegisters, row, Instruction.guardRegisters, Instruction.UsesOnly]
  | halt => simp [step, Program.guardRegisters, row, Instruction.guardRegisters] at transition

/-- Every transition of a guarded program is an original program transition. -/
theorem step_guardRegisters {program : Program Reg Label} {allowed : Reg → Bool}
    {before after : State Reg Label}
    (transition : step (program.guardRegisters allowed) before = some after) :
    step program before = some after := by
  have same := (checked_guardRegisters transition).1
  unfold step at transition ⊢
  rw [same]
  exact transition

/-- A finite guarded run is the identical finite run in the original program. -/
theorem advance_guardRegisters {program : Program Reg Label} {allowed : Reg → Bool}
    {before after : State Reg Label} {n : Nat}
    (run : OpenTuring.PartialRun.advance (step (program.guardRegisters allowed)) before n = some after) :
    OpenTuring.PartialRun.advance (step program) before n = some after := by
  induction n generalizing before with
  | zero => exact run
  | succ n ih =>
      cases first : step (program.guardRegisters allowed) before with
      | none => simp [OpenTuring.PartialRun.advance, first] at run
      | some middle =>
          have original := step_guardRegisters first
          simp only [OpenTuring.PartialRun.advance, first, Option.bind_some] at run
          simpa only [OpenTuring.PartialRun.advance, original, Option.bind_some] using ih run

end OpenTuring.RegisterMachine
