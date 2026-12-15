module

public import OpenTuring.RegisterMachine.Support

/-! A decoder site whose return paths depend on the post-instruction support.
The caller still checks `Instruction.Supports` for transfer to successor sites.
Only a positive decrement branch may be omitted, and only for a register
known to be zero in the incoming frame. -/

@[expose] public section
namespace OpenTuring.RegisterMachine

/-- Physical tests at one site. The label and payload of the site can be
captured in these functions; no gate encoding or tape layout is prescribed. -/
structure SupportedRoutes (Reg : Type u) (Label : Type v) where
  increment : Reg → Bool
  decrement : Reg → Bool
  success : (Reg → Bool) → Label → Bool
  zero : (Reg → Bool) → Label → Bool
  jump : Label → Bool
  halt : Bool

namespace SupportedRoutes
variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]
variable (routes : SupportedRoutes Reg Label) (mask : Reg → Bool)

def check : Instruction Reg Label → Bool
  | .halt => routes.halt
  | .jmp next => routes.jump next
  | .inc r next => routes.increment r && routes.success (Store.set mask r true) next
  | .decNZ r zero positive =>
      routes.decrement r && routes.zero (Store.set mask r false) zero &&
        (!mask r || routes.success mask positive)

/-- Physical obligations for a single instruction. A zero return is mandatory;
the success return for a decrement is required precisely on allowed inputs. -/
def Valid : Instruction Reg Label → Prop
  | .halt => routes.halt = true
  | .jmp next => routes.jump next = true
  | .inc r next =>
      routes.increment r = true ∧ routes.success (Store.set mask r true) next = true
  | .decNZ r zero positive =>
      routes.decrement r = true ∧ routes.zero (Store.set mask r false) zero = true ∧
        (mask r = true → routes.success mask positive = true)

theorem check_iff (instruction : Instruction Reg Label) :
    routes.check mask instruction = true ↔ routes.Valid mask instruction := by
  cases instruction with
  | halt | jmp => exact Iff.rfl
  | inc => simp only [check, Valid, Bool.and_eq_true]
  | decNZ r zero positive =>
    cases h : mask r <;> simp [check, Valid, h, and_assoc]

/-- A checked decrement of a represented positive register always has a
checked success path, even when other positive paths have been omitted. -/
theorem success_of_positive {r : Reg} {zero positive : Label} {regs : Reg → Nat}
    (checked : routes.check mask (.decNZ r zero positive) = true)
    (supported : Supported mask regs) (value : 0 < regs r) :
    routes.success mask positive = true :=
  ((routes.check_iff mask _).mp checked).2.2 (supported.allowed_of_positive r value)

end SupportedRoutes
end OpenTuring.RegisterMachine
