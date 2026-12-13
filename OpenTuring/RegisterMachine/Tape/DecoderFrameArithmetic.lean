module
public import OpenTuring.RegisterMachine.Tape.DecoderFrameLaws
public import OpenTuring.Machine.Tape.ModelReplay
public import OpenTuring.Machine.Tape.StandardReplay

open OpenTuring.Encoding.Bits
@[expose] public section

namespace OpenTuring.RegisterMachine.DecoderFrame

open OpenTuring.Machine.Tape OpenTuring.Machine.Tape.Model OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def FrameReading.arithmetic (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    FrameReading M M where
  read := code
  after := wordAfter
  push := pushBit
  marks := repeatBit true
  pose := Model.pose
  read_eq c v := by simp only [Model.code, wordAfter_zero]
  nil _ _ := rfl
  bit _ _ _ _ := rfl
  rep _ _ _ _ := rfl
  zero := repeatBit_zero true
  succ := repeatBit_succ true

theorem UnaryLayout.frame_cast (layout : UnaryLayout) (pc : List Bool) (width : Nat) (rs : Registers)
    (v : Nat → Nat) :
    code (layout.frameAtLeast pc width rs) (fun i => (v i : M)) =
      ((encodeLiteral ((layout.frameAtLeast pc width rs).decode v) : Nat) : M) := by
  simp only [UnaryLayout.frameAtLeast, UnaryLayout.schema, Schema.assemble, List.append_nil, List.nil_append, Model.code, pose, WordConfig.decode, facing,
    ↓reduceIte, word_cast, encodeLiteral, encode_cast]

theorem UnaryLayout.decode_eq (layout : UnaryLayout) {pc : List Bool} {p k : Nat} {rs ts : Registers}
    {v w : Nat → Nat} (same : code (layout.frameAtLeast pc p rs) v = code (layout.frameAtLeast pc k ts) w) :
    (layout.frameAtLeast pc p rs).decode v = (layout.frameAtLeast pc k ts).decode w := by
  apply encodeLiteral_injective
  have left : code (layout.frameAtLeast pc p rs) v = encodeLiteral ((layout.frameAtLeast pc p rs).decode v) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc p rs v
  have right : code (layout.frameAtLeast pc k ts) w = encodeLiteral ((layout.frameAtLeast pc k ts).decode w) := by
    simpa only [Arithmetic.natCast_nat] using layout.frame_cast (M := Nat) pc k ts w
  exact left.symm.trans (same.trans right)

end OpenTuring.RegisterMachine.DecoderFrame
