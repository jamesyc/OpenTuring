module

public import OpenTuring.RegisterMachine.Support

/-! Compatibility import connecting the generic support invariant to native registers. -/
@[expose] public section
namespace OpenTuring.RegisterMachine

variable {Reg : Type u}

theorem supportedValue_nat (mask : Reg → Bool) (regs : Reg → Nat) :
    SupportedValue 0 mask regs ↔ Supported mask regs := Iff.rfl

end OpenTuring.RegisterMachine
