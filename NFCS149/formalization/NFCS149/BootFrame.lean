module

public import NFCS149.Boot
public import NFCS149.Controller.FileRoutes
public import OpenTuring.Machine.Binary.Terminal.PackedExtensionality

/-! The certified startup endpoint as a physical seven-register frame.
Packing forgets absolute head position, so the controller origin is recovered
from the native endpoint's head. The complete tape, including its blank tails,
is then determined by the already checked packed endpoint.
-/

@[expose] public section
namespace NFCS149
open OpenTuring.Machine.Binary.Terminal

def bootRegisters : List Nat := [0, 0, 9, 0, 30, 0, 49]
def bootSuffix : List Bool := [false, false, true]

set_option maxRecDepth 100000 in
theorem boot_frame_pack (base : Int) :
    (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).pack = boot := by
  rfl

/-- An exact native configuration after the finite startup replay. No eighth
register block is silently inserted into this statement. -/
theorem native_boot_frame : ∃ base : Int, machine.steps 431118 Config.init =
    (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).toConfig := by
  let endpoint := machine.zsteps 431118 ZConfig.init
  let base := endpoint.head - 39
  refine ⟨base, ?_⟩
  have head : endpoint.head =
      (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).head := by
    change endpoint.head = base + 39
    dsimp only [base]
    omega
  have packed : endpoint.pack =
      (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).pack :=
    native_boot.trans (boot_frame_pack base).symm
  have native := ZConfig.toConfig_eq_of_pack_eq head packed
  simpa only [endpoint, TM.zsteps_toConfig, ZConfig.init_toConfig] using native

end NFCS149
