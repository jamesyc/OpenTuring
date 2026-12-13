module

public import OpenTuring.RegisterMachine.Tape.UnaryDecoder
public import ZF171.Bridge
public import ZF171.Verification.Boot
public import ZF171.Verification.Sites0
public import ZF171.Verification.Sites1
public import ZF171.Verification.Sites2
public import ZF171.Verification.Sites3
public import ZF171.Verification.Sites4
public import ZF171.Verification.Sites5
public import ZF171.Verification.Sites6
public import ZF171.Verification.Sites7

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData
open OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine OpenTuring.Verification

theorem decoder_valid (pc : Fin registerProgramSize) :
    (hardware.decoderChecks candidate 169 path).checkLiveSite
      nativeInlineRegisterProgram liveRegisterSite pc = true := by
  have all : Interval siteCheck 0 registerProgramSize :=
    (((interval0.join interval1).join (interval2.join interval3)).join
      ((interval4.join interval5).join (interval6.join interval7))).join intervalTail
  simpa only [siteCheck, pc.isLt, ↓reduceDIte, Fin.eta] using
    all pc.val (Nat.zero_le _) pc.isLt

/-- The literal machine realizes the register program from its verified startup frame. -/
theorem halts_iff_openturing_register_program :
    candidate.Halts ↔ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step program) bootState := by
  have h : candidate.Reaches Config.init bootFrame.toConfig := ⟨7358, boot_exact⟩
  rw [TM.halts_iff_haltsFrom_of_reaches h]
  exact LeftShiftArithHW.haltsFrom_iff_halts_live candidate hardware
    169 program path liveRegisterSite (-8) [] arithmetic_valid decoder_valid bootState rfl 0

theorem halts_iff_register_program :
    ZF171.Halts ↔ OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step program) bootState :=
  ZF171.halts_iff_port.trans halts_iff_openturing_register_program

end ZF171.Verification
