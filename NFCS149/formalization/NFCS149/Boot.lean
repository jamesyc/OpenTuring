module

public import NFCS149.Packed
public meta import NFCS149.Packed
public import OpenTuring.Verification.PackedReplay

/-! A finite startup certificate, replayed from the literal table.
Only seven register blocks have been initialized at this checkpoint.
The missing eighth block requires a separate initialization proof. -/

@[expose] public section
namespace NFCS149
open OpenTuring OpenTuring.Machine

def boot : Packed.Configuration := ⟨127,
  126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,
  9891⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each replay chunk is checked by kernel reduction, including both tape halves. -/
theorem packed_boot : PartialRun.advance (Packed.step packed) Packed.blank 431118 = some boot := by
  replay_segment 128 balanced

/-- Native terminal execution agrees with the certified packed endpoint. -/
theorem native_boot : (machine.zsteps 431118 Binary.Terminal.ZConfig.init).pack = boot :=
  packed_agrees.replay packed_boot

/-- A finite lower bound; no infinite-run conclusion is claimed here. -/
theorem no_halt_through_boot {k : Nat} (bound : k ≤ 431118) :
    ¬ machine.HaltsIn k Binary.Terminal.Config.init :=
  packed_agrees.prefix_not_halted packed_boot (by decide) bound

end NFCS149
