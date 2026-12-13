module

public import ZF159.Machine.Simulation
public import OpenTuring.RegisterMachine.Tape.UnaryBoot

@[expose] public section
namespace ZF159

open FirstOrder FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelTransfer

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Both sides quantify over histories coded in A. No standard-time bound is imposed. -/
theorem internal_iff_register :
    (A ⊨ sigma1Halts machine) ↔ ArithRMHalts A program (ArithRMState.ofNat A initial) :=
  hardware.internal_halts_iff_register hPA (M := machine) (path := path)
    (base := -8) (suffix := []) (offset := 91) initial ⟨42726, boot_exact⟩
    hardware_valid decoder_valid rfl

end ZF159
