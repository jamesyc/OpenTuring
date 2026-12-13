module

public import ZF155.Machine.Decoder
public import ZF155.Machine.Startup

@[expose] public section
namespace ZF155
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.Machine.Binary.Terminal

def bootFrame : ZConfig 155 :=
  hardware.frameZConfig path (-8) [] initial.pc initial.regs 95

theorem boot_exact : machine.steps 42692 Config.init = bootFrame.toConfig := by
  rw [← ZConfig.init_toConfig, ← TM.zsteps_toConfig, Startup.replay, ZConfig.toConfig_eq_iff]
  decide +kernel

theorem halts_iff_register : machine.Halts ↔ OpenTuring.PartialRun.Halts (step program) initial := by
  have reached : machine.Reaches Config.init bootFrame.toConfig := ⟨42692, boot_exact⟩
  rw [TM.halts_iff_haltsFrom_of_reaches reached]
  exact LeftShiftArithHW.haltsFrom_iff_halts_live machine hardware
    169 program path live (-8) [] hardware_valid decoder_valid initial rfl 95

end ZF155
