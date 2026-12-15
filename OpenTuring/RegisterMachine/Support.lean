module

public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.RegisterMachine.SupportMask

/-! A reusable support invariant for register programs.
A false mask bit certifies that a register is zero. Positive decrement
branches preserve the incoming support, while zero branches remove the tested
register. This interface justifies omitted branches and inserted zero tests.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]

def Supported (mask : Reg → Bool) (regs : Reg → Nat) : Prop :=
  SupportedValue 0 mask regs

namespace Supported

omit [DecidableEq Reg] in
theorem mono {source target : Reg → Bool} {regs : Reg → Nat}
    (h : Supported source regs) (included : MaskLe source target) : Supported target regs :=
  SupportedValue.mono (zero := 0) h included

theorem update_true {mask : Reg → Bool} {regs : Reg → Nat}
    (h : Supported mask regs) (r : Reg) (value : Nat) :
    Supported (Store.set mask r true) (Store.set regs r value) :=
  SupportedValue.update_true (zero := 0) h r value

theorem update_allowed {mask : Reg → Bool} {regs : Reg → Nat}
    (h : Supported mask regs) (r : Reg) (value : Nat) (allowed : mask r = true) :
    Supported mask (Store.set regs r value) :=
  SupportedValue.update_allowed (zero := 0) h r value allowed

theorem remove_zero {mask : Reg → Bool} {regs : Reg → Nat}
    (h : Supported mask regs) (r : Reg) (zero : regs r = 0) :
    Supported (Store.set mask r false) regs :=
  SupportedValue.remove_zero (zero := 0) h r zero

omit [DecidableEq Reg] in
theorem allowed_of_positive {mask : Reg → Bool} {regs : Reg → Nat}
    (h : Supported mask regs) (r : Reg) (positive : 0 < regs r) : mask r = true :=
  SupportedValue.allowed_of_ne (zero := 0) h r (Nat.ne_of_gt positive)

end Supported

/-- A program's abstract transition contract. A known-zero register has no
positive edge obligation because the corresponding concrete edge is impossible. -/
def Instruction.Supports (mask : Label → Reg → Bool) (pc : Label) : Instruction Reg Label → Prop
  | .inc r next => MaskLe (Store.set (mask pc) r true) (mask next)
  | .decNZ r zero positive =>
      MaskLe (Store.set (mask pc) r false) (mask zero) ∧
      (mask pc r = true → MaskLe (mask pc) (mask positive))
  | .jmp next => MaskLe (mask pc) (mask next)
  | .halt => True

theorem support_step (program : Program Reg Label) (mask : Label → Reg → Bool)
    (checked : ∀ pc, (program pc).Supports mask pc) {s t : State Reg Label}
    (supported : Supported (mask s.pc) s.regs) (next : step program s = some t) :
    Supported (mask t.pc) t.regs := by
  have valid := checked s.pc
  cases instruction : program s.pc with
  | halt => simp [step, instruction] at next
  | inc r label =>
    simp only [step, instruction, Option.some.injEq] at next
    subst t
    exact (supported.update_true r _).mono (by simpa [instruction, Instruction.Supports] using valid)
  | jmp label =>
    simp only [step, instruction, Option.some.injEq] at next
    subst t
    exact supported.mono (by simpa [instruction, Instruction.Supports] using valid)
  | decNZ r zero positive =>
    rw [instruction] at valid
    change MaskLe (Store.set (mask s.pc) r false) (mask zero) ∧
      (mask s.pc r = true → MaskLe (mask s.pc) (mask positive)) at valid
    cases value : s.regs r with
    | zero =>
      simp only [step, instruction, value, Option.some.injEq] at next
      subst t
      exact (supported.remove_zero r value).mono valid.1
    | succ n =>
      simp only [step, instruction, value, Option.some.injEq] at next
      subst t
      have allowed := supported.allowed_of_positive r (by omega)
      exact (supported.update_allowed r n allowed).mono (valid.2 allowed)

/-- Executable inclusion test for finite register domains. -/
def checkMaskLe {count : Nat} (source target : Fin count → Bool) : Bool :=
  (List.finRange count).all (fun r => !source r || target r)

theorem checkMaskLe_sound {count : Nat} {source target : Fin count → Bool}
    (checked : checkMaskLe source target = true) : MaskLe source target := by
  intro r present
  have h := List.all_eq_true.mp checked r (by simp)
  simpa only [present, Bool.not_true, Bool.false_or] using h

/-- Executable abstract transition checker, with no positive obligation for
known-zero registers. -/
def Instruction.checkSupport {count : Nat} (mask : Label → Fin count → Bool) (pc : Label) :
    Instruction (Fin count) Label → Bool
  | .inc r next => checkMaskLe (Store.set (mask pc) r true) (mask next)
  | .decNZ r zero positive =>
      checkMaskLe (Store.set (mask pc) r false) (mask zero) &&
        (!mask pc r || checkMaskLe (mask pc) (mask positive))
  | .jmp next => checkMaskLe (mask pc) (mask next)
  | .halt => true

theorem Instruction.checkSupport_sound {count : Nat} (mask : Label → Fin count → Bool)
    (pc : Label) (instruction : Instruction (Fin count) Label)
    (checked : instruction.checkSupport mask pc = true) : instruction.Supports mask pc := by
  cases instruction with
  | inc r next => exact checkMaskLe_sound checked
  | jmp next => exact checkMaskLe_sound checked
  | halt => trivial
  | decNZ r zero positive =>
    have h : checkMaskLe (Store.set (mask pc) r false) (mask zero) = true ∧
        (!mask pc r || checkMaskLe (mask pc) (mask positive)) = true := by
      simpa only [Instruction.checkSupport, Bool.and_eq_true] using checked
    refine ⟨checkMaskLe_sound h.1, ?_⟩
    intro present
    apply checkMaskLe_sound
    simpa only [present, Bool.not_true, Bool.false_or] using h.2

end OpenTuring.RegisterMachine
