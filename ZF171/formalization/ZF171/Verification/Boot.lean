module

public import ZF171.Verification.Model
meta import ZF171.Verification.Model
import OpenTuring.Verification.ZipperReplay

@[expose] public section

namespace ZF171.Verification

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine

/-- Complete zipper configuration reached at the end of the boot trace. -/
def bootPoint : ZConfig 171 :=
  ⟨some 106, -8, ⟨[false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false], true, [false, true, true, true, true, true, true, false]⟩⟩

/-- The exact table reaches the nine-register frame at site 12 after 7,358 raw transitions. -/
theorem boot_zsteps : candidate.zsteps 7358 ZConfig.init = bootPoint := by
  replay_zipper 256

/-- Absolute-tape form of the verified nine-register boot sequence. -/
theorem boot_exact : candidate.steps 7358 Config.init = bootFrame.toConfig := by
  have frame : bootPoint.toConfig = bootFrame.toConfig :=
    (ZConfig.toConfig_eq_iff _ _).mpr (by decide +kernel)
  calc
    candidate.steps 7358 Config.init =
        candidate.steps 7358 (ZConfig.init (N := 171)).toConfig :=
      congrArg (candidate.steps 7358) ZConfig.init_toConfig.symm
    _ = (candidate.zsteps 7358 ZConfig.init).toConfig :=
      (TM.zsteps_toConfig candidate 7358 ZConfig.init).symm
    _ = bootPoint.toConfig := congrArg ZConfig.toConfig boot_zsteps
    _ = bootFrame.toConfig := frame
end ZF171.Verification
