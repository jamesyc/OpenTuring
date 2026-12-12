module

public import ZF155.Machine.Simulation
public import Turing.RegisterMachine.Tape.UnaryDecoderReflection

@[expose] public section
namespace ZF155

open FirstOrder FirstOrder.Language
open Turing.Machine.Binary.Terminal Turing.RegisterMachine
open Turing.Arithmetic.Model Turing.Arithmetic.Model.BinaryHistory
open Turing.Arithmetic.Model.BinaryHistory.ArithBoot
open Turing.RegisterMachine.ModelTransfer Turing.RegisterMachine.UnaryDecoder
open Turing.RegisterMachine.UnaryDecoder.LeftShiftArithHW

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The standard boot prefix transports to the same register frame in any PA model. -/
theorem internal_boot :
    ArithReach A machine (initZConfigA A)
      (frameCodeA A hardware path [] (ArithRMState.ofNat A initial) (ofNatA A 95)) := by
  have start : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := 155))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  rw [start, ← frameCodeA_ofNat hPA hardware path (-8) [] initial 95]
  exact reaches_arithReachA hPA (by rw [ZConfig.init_toConfig]; exact ⟨42692, boot_exact⟩)

/-- Both sides quantify over histories coded in A. No standard-time bound is imposed. -/
theorem internal_iff_register :
    (A ⊨ sigma1Halts machine) ↔ ArithRMHalts A program (ArithRMState.ofNat A initial) := by
  rw [realize_sigma1Halts hPA]
  constructor
  · rintro ⟨k, a, b, z, run, halt⟩
    apply arith_rmHalts_of_haltsFrom hPA machine hardware 169 program path live []
      hardware_valid decoder_valid _ rfl (ofNatA A 95)
    apply arithHaltsFrom_of_reach_bwd hPA (internal_boot hPA) _ ⟨z, ⟨k, a, b, run⟩, halt⟩
    simp only [frameCodeA, winCfgA, cFstA, pa_cUnpair_cPair hPA]
    exact pa_ofNat_succ_ne_zero hPA hardware.root.val
  · intro run
    have sim := arith_haltsFrom_of_rmHalts hPA machine hardware 169 program path live []
      hardware_valid decoder_valid _ rfl (ofNatA A 95) run
    obtain ⟨z, ⟨k, a, b, hist⟩, halt⟩ := arithHaltsFrom_of_reach hPA (internal_boot hPA) sim
    exact ⟨k, a, b, z, hist, halt⟩

end ZF155
