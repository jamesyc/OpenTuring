module
public import NFCS149.PhysicalStartup
public import NFCS149.RegisterEpoch

/-! Complete standard-natural calibration of the literal blank-start machine.
Startup, missing-register installation, every native command, and the actual
refill scheduler are proved before this final composition. -/
@[expose] public section
namespace NFCS149

theorem halts_iff_generated_two : machine.Halts ↔ Calculus.Generated 2 :=
  PhysicalStartup.halts_iff_epoch.trans RegisterEpoch.native_halts_iff

end NFCS149
