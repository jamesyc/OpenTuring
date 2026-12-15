module

public import OpenTuring.Store

/-! Support masks for arbitrary register value types with a designated zero.
The finite instruction support certificates are independent of the value type.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine

variable {Reg : Type u} {Value : Type v}

def MaskLe (source target : Reg → Bool) : Prop :=
  ∀ r, source r = true → target r = true

def SupportedValue (zero : Value) (mask : Reg → Bool) (regs : Reg → Value) : Prop :=
  ∀ r, mask r = false → regs r = zero

namespace SupportedValue

theorem mono {zero : Value} {source target : Reg → Bool} {regs : Reg → Value}
    (supported : SupportedValue zero source regs) (included : MaskLe source target) :
    SupportedValue zero target regs := by
  intro r absent
  cases bit : source r with
  | false => exact supported r bit
  | true => have present := included r bit; rw [absent] at present; contradiction

variable [DecidableEq Reg]

theorem update_true {zero : Value} {mask : Reg → Bool} {regs : Reg → Value}
    (supported : SupportedValue zero mask regs) (r : Reg) (value : Value) :
    SupportedValue zero (Store.set mask r true) (Store.set regs r value) := by
  intro i absent
  by_cases same : i = r
  · subst i; simp at absent
  · simp only [Store.get_set_other _ _ _ _ same] at absent ⊢
    exact supported i absent

theorem update_allowed {zero : Value} {mask : Reg → Bool} {regs : Reg → Value}
    (supported : SupportedValue zero mask regs) (r : Reg) (value : Value) (allowed : mask r = true) :
    SupportedValue zero mask (Store.set regs r value) := by
  intro i absent
  by_cases same : i = r
  · subst i; rw [allowed] at absent; contradiction
  · simp only [Store.get_set_other _ _ _ _ same]
    exact supported i absent

theorem remove_zero {zero : Value} {mask : Reg → Bool} {regs : Reg → Value}
    (supported : SupportedValue zero mask regs) (r : Reg) (value : regs r = zero) :
    SupportedValue zero (Store.set mask r false) regs := by
  intro i absent
  by_cases same : i = r
  · subst i; exact value
  · simp only [Store.get_set_other _ _ _ _ same] at absent
    exact supported i absent

omit [DecidableEq Reg] in
theorem allowed_of_ne {zero : Value} {mask : Reg → Bool} {regs : Reg → Value}
    (supported : SupportedValue zero mask regs) (r : Reg) (nonzero : regs r ≠ zero) : mask r = true := by
  cases bit : mask r with
  | false => exact (nonzero (supported r bit)).elim
  | true => rfl

end SupportedValue

end OpenTuring.RegisterMachine
