module
public import OpenTuring.RegisterMachine.Tape.DecoderFrameLaws
public import OpenTuring.RegisterMachine.Decoder.Soundness

/-! Turn local symbolic unary-frame transitions into a positive native simulation.
Label encoding, step evidence and terminal detection are independent parameters. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.DecoderFrame
open OpenTuring.Machine.Tape OpenTuring.Machine.Packed

variable {Label : Type u} {Address : Type v}

namespace UnaryLayout
variable (layout : UnaryLayout) (width : Nat) (encode : Address → List Bool)

/-- Only the branches that grow the slack region need the width bound. -/
def Fits : Instruction Nat Address → Prop
  | .inc r dst | .decNZ r _ dst => r < layout.count ∧ (encode dst).length ≤ width
  | _ => True

def represents (addr : Label → Address) (s : State Nat Label) (c : Configuration) : Prop :=
  ∃ slack, c = (layout.frameAtLeast (encode (addr s.pc)) width «variables»).decode
    (layout.values s.regs slack)

theorem sound (addr : Label → Address) (target : Configuration → Option Configuration)
    (edge : WordConfig → WordConfig → Prop) (stop : WordConfig → Prop)
    (accepts : Label → Instruction Nat Label → Prop)
    (sites : ∀ {pc instr}, accepts pc instr →
      Site (fun a => layout.frameAtLeast (encode a)) width edge stop (addr pc)
        (instr.map id addr) ∧ layout.Fits width encode (instr.map id addr))
    (positive : ∀ {pc rs dst}, edge (layout.frameAtLeast (encode pc) width rs) dst →
      ∀ v, ∃ n, 0 < n ∧ PartialRun.advance target
        ((layout.frameAtLeast (encode pc) width rs).decode v) n = some (dst.decode v))
    (halts : ∀ {src}, stop src → ∀ v, PartialRun.Halts target (src.decode v)) :
    DecoderSoundness accepts target (layout.represents width encode addr) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro s c r dst represented checked
      obtain ⟨e, rfl⟩ := represented
      obtain ⟨path, hr, len⟩ := sites checked
      obtain ⟨n, pos, runTo⟩ := positive (pc := addr s.pc) path (layout.values s.regs e)
      exact ⟨n, _, pos, runTo, e + 1,
        FrameReading.native.increment layout _ width len r hr s.regs e⟩
    · intro s c r z p represented checked empty
      obtain ⟨e, rfl⟩ := represented
      obtain ⟨⟨path, _⟩, hr, _⟩ := sites checked
      obtain ⟨n, pos, runTo⟩ := positive (pc := addr s.pc) path (layout.values s.regs e)
      have same := FrameReading.native.empty layout (encode (addr s.pc)) width r hr s.regs e empty
      have run := (congrArg (fun c => PartialRun.advance target c n) same.symm).trans runTo
      exact ⟨n, _, pos, run, e, FrameReading.native.empty layout _ width r hr s.regs e empty⟩
    · intro s c r z p k represented checked value
      obtain ⟨e, rfl⟩ := represented
      obtain ⟨⟨_, path⟩, hr, len⟩ := sites checked
      obtain ⟨n, pos, runTo⟩ := positive (pc := addr s.pc) path (layout.values (Store.set s.regs r k) e)
      have same := FrameReading.native.decrement_source layout (encode (addr s.pc)) width r hr s.regs e k value.symm
      have run := (congrArg (fun c => PartialRun.advance target c n) same.symm).trans runTo
      exact ⟨n, _, pos, run, e + 1, FrameReading.native.grow layout _ width len _ e⟩
    · intro s c dst represented checked
      obtain ⟨e, rfl⟩ := represented
      obtain ⟨n, pos, runTo⟩ := positive (pc := addr s.pc) (sites checked).1 (layout.values s.regs e)
      exact ⟨n, _, pos, runTo, e, rfl⟩
  · intro s c represented checked
    obtain ⟨e, rfl⟩ := represented
    exact halts (sites checked).1 (layout.values s.regs e)

end UnaryLayout
end OpenTuring.RegisterMachine.DecoderFrame
