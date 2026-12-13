module

public import ZF155.Machine.Simulation
public import Turing.RegisterMachine.Tape.UnaryBoot

@[expose] public section
namespace ZF155

open FirstOrder FirstOrder.Language
open Turing.Arithmetic.Model Turing.Arithmetic.Model.BinaryHistory
open Turing.RegisterMachine.ModelTransfer

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Both sides quantify over histories coded in A. No standard-time bound is imposed. -/
theorem internal_iff_register :
    (A ⊨ sigma1Halts machine) ↔ ArithRMHalts A program (ArithRMState.ofNat A initial) :=
  hardware.internal_halts_iff_register hPA (M := machine) (path := path)
    (base := -8) (suffix := []) (offset := 95) initial ⟨42692, boot_exact⟩
    hardware_valid decoder_valid rfl

end ZF155
