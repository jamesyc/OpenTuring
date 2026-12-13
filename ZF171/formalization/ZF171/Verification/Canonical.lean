module

public import ZF171.Verification.RegisterEquivalence
public import OpenTuring.RegisterMachine.Checkpoints
public import OpenTuring.RegisterMachine.Bypass
public import OpenTuring.RegisterMachine.Renaming

/-!
# The canonical entry to the command-word enumerator

The initial register values are physical. The prefix below runs 205 instructions
of the physical inline program. We then undo its jump bypasses and the physical
register permutation, identifying logical register 0 as the candidate-word counter.
-/

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine

def canonicalState : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨21, fun r => if r.val = 0 then 2 else 0⟩

def physicalCanonical : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨canonicalState.pc, fun r => canonicalState.regs (logicalRegister r)⟩

open OpenTuring.PartialRun (Schedule)
private def checkpoint_16 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨12, fun r => [2, 0, 2, 0, 0, 0, 0, 0, 7].getD r.val 0⟩

private def checkpoint_32 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨19, fun r => [3, 0, 2, 0, 0, 0, 0, 0, 4].getD r.val 0⟩

private def checkpoint_48 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨38, fun r => [3, 0, 2, 0, 0, 0, 1, 4, 0].getD r.val 0⟩

private def checkpoint_64 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨2621, fun r => [3, 0, 3, 0, 0, 0, 1, 0, 5].getD r.val 0⟩

private def checkpoint_80 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨2625, fun r => [3, 0, 4, 0, 0, 0, 1, 6, 0].getD r.val 0⟩

private def checkpoint_96 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨14, fun r => [2, 0, 4, 0, 0, 0, 1, 0, 0].getD r.val 0⟩

private def checkpoint_112 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨20, fun r => [0, 0, 4, 0, 0, 0, 1, 1, 0].getD r.val 0⟩

private def checkpoint_128 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨38, fun r => [0, 0, 4, 1, 0, 0, 2, 2, 0].getD r.val 0⟩

private def checkpoint_144 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨2620, fun r => [0, 0, 2, 1, 0, 0, 2, 0, 6].getD r.val 0⟩

private def checkpoint_160 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨1, fun r => [0, 0, 2, 1, 0, 0, 2, 5, 1].getD r.val 0⟩

private def checkpoint_176 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨22, fun r => [0, 0, 2, 0, 0, 0, 2, 0, 0].getD r.val 0⟩

private def checkpoint_192 : State (Fin registerCount) (Fin registerProgramSize) :=
  ⟨2625, fun r => [0, 0, 0, 0, 0, 0, 2, 2, 0].getD r.val 0⟩

private def bootSchedule :
    Schedule (OpenTuring.RegisterMachine.State (Fin registerCount) (Fin registerProgramSize)) := [
  (16, checkpoint_16),
  (16, checkpoint_32),
  (16, checkpoint_48),
  (16, checkpoint_64),
  (16, checkpoint_80),
  (16, checkpoint_96),
  (16, checkpoint_112),
  (16, checkpoint_128),
  (16, checkpoint_144),
  (16, checkpoint_160),
  (16, checkpoint_176),
  (16, checkpoint_192),
  (13, physicalCanonical)]

private theorem bootSchedule_valid :
    Schedule.Valid (OpenTuring.RegisterMachine.step nativeInlineRegisterProgram) bootState
      bootSchedule := by
  -- Check each short run separately so kernel evaluation stays bounded.
  repeat' first
    | exact .nil _
    | refine .cons (Schedule.checkSegment_sound OpenTuring.RegisterMachine.State.checkEq_sound
        (by decide +kernel)) ?_


theorem starts_canonical :
    OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step program) bootState ↔
      OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step program) physicalCanonical :=
  bootSchedule_valid.halts_iff

/-- Each verified segment can also be replayed in an arbitrary model of PA. -/
theorem lift_boot_segments {Q : State (Fin registerCount) (Fin registerProgramSize) → Prop}
    (lift : ∀ {k : Nat} {x y : State (Fin registerCount) (Fin registerProgramSize)},
      OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step program) x k = some y → Q y → Q x)
    (goal : Q physicalCanonical) : Q bootState :=
  bootSchedule_valid.backward (fun ran h => lift ran h) goal

theorem recordBypass_valid : Bypasses nativePhysicalRegisterProgram nativeInlineRegisterProgram :=
  fun pc => registerDAG.inline_bypasses physicalRegister (fun _ => .halt)
    (by intros pc target impossible; cases impossible) (pc.cast registerDAG_size.symm)

theorem recordPermProg_eq (pc : Fin registerProgramSize) :
    nativePhysicalRegisterProgram pc = (nativeLogicalRegisterProgram pc).map physicalRegister id :=
  registerDAG.program_map physicalRegister (fun _ => .halt) (pc.cast registerDAG_size.symm)

def registerPermutation : Fin registerCount ≃ Fin registerCount where
  toFun := physicalRegister
  invFun := logicalRegister
  left_inv r := of_decide_eq_true
    ((List.all_eq_true.mp registerPermutation_left_inv) r (List.mem_finRange r))
  right_inv r := of_decide_eq_true
    ((List.all_eq_true.mp registerPermutation_right_inv) r (List.mem_finRange r))

theorem halts_iff_canonical :
    ZF171.Halts ↔ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step nativeLogicalRegisterProgram) canonicalState := by
  have bypass := halts_bypass_iff nativePhysicalRegisterProgram nativeInlineRegisterProgram
    recordBypass_valid physicalCanonical
  have renamed : nativeLogicalRegisterProgram.rename registerPermutation (Equiv.refl _) =
      nativePhysicalRegisterProgram := (funext recordPermProg_eq).symm
  have permutation := OpenTuring.PartialRun.halts_map_iff
    (fun s => s.rename registerPermutation (Equiv.refl _))
    (step_rename nativeLogicalRegisterProgram registerPermutation (Equiv.refl _)) canonicalState
  rw [renamed] at permutation
  exact halts_iff_register_program.trans
    (starts_canonical.trans (bypass.symm.trans permutation.symm))

end ZF171.Verification
