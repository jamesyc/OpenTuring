/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.Internal.ArithVM
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderReflection

/-! Reflect an internal halting computation through the checked startup, bypass and allocation. -/

@[expose] public section

namespace ZF171.Internal

open ZF171.VM.TreeData

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal
open ZF171.Verification
open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
open OpenTuring.RegisterMachine.UnaryDecoder OpenTuring.RegisterMachine.UnaryDecoder.LeftShiftArithHW
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.RegisterMachine.ModelTransfer
section MainVMSoundness

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- A halting history yields a register-program halting history from the bootstrap state. -/
theorem inlineHalts_of_sigma1Halts (hsig : A ⊨ sigma1Halts candidate) :
    ArithRMHalts A program (ArithRMState.ofNat A bootState) := by
  rcases (realize_sigma1Halts hPA candidate).mp hsig with ⟨k, a, b, z_halt, htr, hq_halt⟩
  have start : ArithHaltsFrom A candidate (initZConfigA A) :=
    ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have reach : ArithReach A candidate (initZConfigA A)
      (frameCodeA A hardware path [] (ArithRMState.ofNat A bootState) (ofNatA A 0)) := by
    rw [← frameCodeA_ofNat hPA hardware path (-8) [] bootState 0]
    exact ArithBoot.recordMachine_boot_arithA hPA
  have live : cFstA A (frameCodeA A hardware path [] (ArithRMState.ofNat A bootState)
      (ofNatA A 0)) ≠ zeroA A := by
    unfold frameCodeA winCfgA
    simp only [cFstA, pa_cUnpair_cPair hPA]
    exact pa_ofNat_succ_ne_zero hPA hardware.root.val
  exact arith_rmHalts_of_haltsFrom hPA candidate hardware 169 program path liveRegisterSite []
    arithmetic_valid decoder_valid (ArithRMState.ofNat A bootState) rfl (ofNatA A 0)
    (arithHaltsFrom_of_reach_bwd hPA reach live start)

/-- Reflection of a candidate halting history to its canonical logical register program. -/
theorem zf171_rmHalts_of_sigma1Halts (hsig : A ⊨ sigma1Halts candidate) :
    ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A) := by
  have back : ArithRMHalts A program (ArithRMState.ofNat A bootState) →
      ArithRMHalts A program (ArithRMState.ofNat A physicalCanonical) :=
    lift_boot_segments
      (Q := fun st => ArithRMHalts A program (ArithRMState.ofNat A st) →
        ArithRMHalts A program (ArithRMState.ofNat A physicalCanonical))
      (fun h hq hh => hq (arithRMHalts_of_rmStepsEq_bwd hPA h hh)) id
  have physical := arithRMHalts_bypass_bwd hPA nativePhysicalRegisterProgram nativeInlineRegisterProgram recordBypass_valid _
    (back (inlineHalts_of_sigma1Halts hPA hsig))
  have perm := (arithRMHalts_congr_prog nativePhysicalRegisterProgram
    (fun pc => (nativeLogicalRegisterProgram pc).map physicalRegister id) recordPermProg_eq _).mp physical
  exact (arithRMHalts_perm_iff hPA physicalRegister logicalRegister
    registerPermutation_left_inv registerPermutation_right_inv nativeLogicalRegisterProgram _).mp perm

/-- The literal machine and the canonical logical register program halt in the same PA models. -/
theorem recordMachine_sigma1Halts_iff_rmHalts :
    (A ⊨ sigma1Halts candidate) ↔
      ArithRMHalts A nativeLogicalRegisterProgram (arithRecordCanonicalState A) :=
  ⟨zf171_rmHalts_of_sigma1Halts hPA, zf171_sigma1Halts_of_rmHalts hPA⟩

end MainVMSoundness

end ZF171.Internal
