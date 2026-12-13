/- Adapted from I3-276 at OpenTuring commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module

public import Berkeley_279.Machine.GraphExecution
public import Berkeley_279.Machine.Decoder
public meta import Berkeley_279.Machine.Decoder
public meta import OpenTuring.Verification.PackedReplay
public import OpenTuring.RegisterMachine.Decoder.Soundness

open OpenTuring.Machine.Simulation (Terminates)
@[expose] public section

open Berkeley_279.Machine

namespace Berkeley_279.Native.Decoder

open OpenTuring.Machine OpenTuring.Machine.Packed
open OpenTuring.RegisterMachine (DecoderSoundness)

abbrev State := OpenTuring.RegisterMachine.State Nat Nat

abbrev step := OpenTuring.RegisterMachine.step program

def accepts (pc : Nat) (instr : OpenTuring.RegisterMachine.Instruction Nat Nat) : Prop :=
  verifySite (addr pc) (decode instr) = true ∧ Valid (decode instr)

abbrev frame := layout.represents 55 controlBits addr

theorem decoderSound : DecoderSoundness accepts (Packed.step mirrorMachine) frame := by
  apply layout.sound 55 controlBits addr _ FirstTrace (fun c => checkStop c = true) accepts
    _ positive_edge checkStop_sound
  intro pc instr h
  refine ⟨verifySite_first h.1, ?_⟩
  change layout.Fits 55 controlBits (decode instr)
  have valid := h.2
  cases e : decode instr <;> rw [e] at valid <;>
    simpa only [OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.Fits, Valid,
      layout, controlBits_length] using valid

variable (verifiedAt : ∀ i, i < count →
  verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)))

include verifiedAt in
theorem simulation : OpenTuring.Machine.Simulation.SegmentSimulation step (Packed.step mirrorMachine)
    (fun s c => s.pc < count ∧ frame s c) :=
  decoderSound.segmentSimulation program (· < count)
    (fun pc active => by
      exact verifiedAt pc active)
    (fun {s _} _ next => OpenTuring.RegisterMachine.step_preserves_scope program _ (targets_valid s.pc) next)

/-- The literal bootstrap reaches the first main-loop test with logical
`nextproof = 2`; its physical register slot is six. -/
def start : State := ⟨21, fun r => if r = 6 then 2 else 0⟩

def startFrame : Configuration := (Berkeley_279.Native.frame (addr start.pc) 55 «variables»).decode (layout.values start.regs 126)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem blank_to_start : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step mirrorMachine) blank 72604 = some startFrame := by
  replay_segment 2048

theorem start_halting_iff : OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) blank ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step mirrorMachine) startFrame :=
  OpenTuring.PartialRun.halts_iff_of_advance blank_to_start

include verifiedAt in
/-- The exact supplied 279-state table halts exactly when this concrete native
register program does. The supplied site checks are the only premise here. -/
theorem graph_blank_halting_iff_of :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Berkeley_279.Machine.machine) blank ↔ Terminates step start := by
  apply reflected_blank_halting_iff.symm.trans
  apply start_halting_iff.trans
  simpa only [Terminates.iff_halts, OpenTuring.PartialRun.Halts] using
    (simulation verifiedAt).halts_iff (s := start) (c := startFrame) ⟨by decide, 126, rfl⟩

end Berkeley_279.Native.Decoder
