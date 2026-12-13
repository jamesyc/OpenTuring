module
public import Berkeley_279.Machine.Literal
public meta import Berkeley_279.Machine.Literal
public meta import OpenTuring.Verification.PackedReplay
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation
@[expose] public section

namespace Berkeley_279.Machine

open OpenTuring.Machine.Packed

/-- Literal configuration after 72,604 transitions. This definition makes no
claim about the intended meaning of its tape as a register-machine state. -/
def boot : Configuration :=
  ⟨141, 0x15d554fffffffffffffffffffffffffffffffffffffffffffff, 0xfc⟩

section
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

/-- A finite startup calculation. The replay tactic proposes checkpoints;
each transition segment is then checked by kernel reduction. -/
theorem blank_to_boot : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) blank 72604 = some boot := by
  replay_segment 2048

/-- Removing the verified finite prefix preserves and reflects halting. -/
theorem boot_halting_iff : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) boot :=
  OpenTuring.PartialRun.halts_iff_of_advance blank_to_boot

end
end Berkeley_279.Machine
