module
public import OpenTuring.RegisterMachine.Basic
public import Mathlib.Logic.Equiv.Defs

/-! Renaming control and register names preserves every configuration of a run. -/
@[expose] public section

namespace OpenTuring.RegisterMachine

variable {R S Q L : Type*}

def Program.rename (program : Program R Q) (register : R ≃ S) (label : Q ≃ L) : Program S L :=
  fun q => (program (label.symm q)).map register label

def State.rename (state : State R Q) (register : R ≃ S) (label : Q ≃ L) : State S L :=
  ⟨label state.pc, state.regs ∘ register.symm⟩

private theorem rename_write [DecidableEq R] [DecidableEq S] (e : R ≃ S)
    (regs : R → Nat) (r : R) (v : Nat) :
    Store.set regs r v ∘ e.symm = Store.set (regs ∘ e.symm) (e r) v := by
  funext s
  simp only [Function.comp_apply, Store.set, Equiv.symm_apply_eq]

theorem step_rename [DecidableEq R] [DecidableEq S] (program : Program R Q)
    (register : R ≃ S) (label : Q ≃ L) (s : State R Q) :
    (step program s).map (·.rename register label) =
      step (program.rename register label) (s.rename register label) := by
  simp only [step, Program.rename, State.rename, Equiv.symm_apply_apply, Function.comp_apply]
  cases program s.pc with
  | inc r q => simp [Instruction.map, rename_write]
  | decNZ r z p =>
    cases h : s.regs r <;> simp [Instruction.map, h, rename_write]
  | jmp q => rfl
  | halt => rfl

theorem advance_rename [DecidableEq R] [DecidableEq S] (program : Program R Q)
    (register : R ≃ S) (label : Q ≃ L) (s : State R Q) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step program) s n).map (·.rename register label) =
      OpenTuring.PartialRun.advance (step (program.rename register label)) (s.rename register label) n :=
  OpenTuring.PartialRun.advance_map _ (step_rename program register label) s n

end OpenTuring.RegisterMachine
