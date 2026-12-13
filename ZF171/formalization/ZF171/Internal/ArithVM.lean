/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.Verification.Canonical
public import ZF171.Internal.ArithInterface
public import OpenTuring.RegisterMachine.ModelTransfer
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderArithmetic

/-! The bootloader lift and assembly of ZF171 arithmetic VM halting. -/

@[expose] public section

namespace ZF171.Internal

open ZF171.VM.TreeData

open FirstOrder FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelTransfer
open ZF171.Verification
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.Machine.Binary.Terminal.Window

namespace ArithBoot
open OpenTuring.Arithmetic.Model.BinaryHistory.ArithBoot

section BootInModel

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
/-- **Concrete `Bootloader` Lift**: in ANY model `A ⊨ PA`, `recordMachine` reaches the coded
booted configuration `recordBootedZConfig` from `initZConfigA A`. -/
theorem recordMachine_boot_arithA :
    ArithReach A candidate (initZConfigA A) (ofNatA A (zConfigToNat bootFrame)) := by
  have hinit : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := 171))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  rw [hinit]
  exact reaches_arithReachA hPA (by rw [ZConfig.init_toConfig]; exact ⟨7358, boot_exact⟩)

end BootInModel

end ArithBoot

section RecordSigma1

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The modified register program's internal halting entails the existence of an
internal history for the literal 171-state machine in the same model. -/
theorem zf171_haltingHistory_of_rmHalts
    (hrm : ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A)) :
    ∃ k a b : A, IsHaltingHistoryA A candidate k a b := by
  have perm := (arithRMHalts_perm_iff hPA physicalRegister logicalRegister
    registerPermutation_left_inv registerPermutation_right_inv nativeLogicalRegisterProgram _).mpr hrm
  have physical : ArithRMHalts A nativePhysicalRegisterProgram (ArithRMState.ofNat A physicalCanonical) :=
    (arithRMHalts_congr_prog nativePhysicalRegisterProgram
      (fun pc => (nativeLogicalRegisterProgram pc).map physicalRegister id) recordPermProg_eq _).mpr perm
  have inline := arithRMHalts_bypass_fwd hPA nativePhysicalRegisterProgram nativeInlineRegisterProgram recordBypass_valid _
    physical
  have boot : ArithRMHalts A program (ArithRMState.ofNat A bootState) :=
    lift_boot_segments (Q := fun st => ArithRMHalts A program (ArithRMState.ofNat A st))
      (fun hc hy => arithRMHalts_of_rmStepsEq hPA hc hy) inline
  have sim := arith_haltsFrom_of_rmHalts hPA candidate hardware 169 program path liveRegisterSite []
    arithmetic_valid decoder_valid _ rfl (ofNatA A 0) boot
  have frame :=
    frameCodeA_ofNat hPA hardware path (-8) [] bootState 0
  rw [← frame] at sim
  rcases arithHaltsFrom_of_reach hPA (ArithBoot.recordMachine_boot_arithA hPA) sim with
    ⟨z, ⟨k, a, b, hz, hsteps, hend⟩, hhalt⟩
  exact ⟨k, a, b, z, ⟨hz, hsteps, hend⟩, hhalt⟩

theorem zf171_sigma1Halts_of_rmHalts
    (hrm : ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A)) :
    A ⊨ sigma1Halts candidate :=
  (realize_sigma1Halts hPA candidate).mpr (zf171_haltingHistory_of_rmHalts hPA hrm)

end RecordSigma1

end ZF171.Internal
