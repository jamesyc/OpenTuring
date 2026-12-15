module
public import OpenTuring.Machine.Tape.UnaryScan
public import OpenTuring.Machine.DecoderWindow
@[expose] public section

namespace OpenTuring.Machine.Tape

open OpenTuring.Machine.Packed

/-- Sliding a mark across a carried zero only exposes the next bit. Two
window checks therefore suffice for all front and rear tape extensions. -/
theorem carry_slide {format : RowFormat} {machine : Machine format} {q ticks : Nat}
    (checked : ∀ b : Fin 2, DecoderWindow.runToMatch machine
      ⟨⟨q, 0, 4+b.val⟩, 0, 3⟩ ticks ⟨⟨q, b.val, 1⟩, 1, 2⟩ = some ticks) :
    Slides machine q false (fun rear => 2*rear) ticks := by
  let src (b : Nat) : DecoderWindow := ⟨⟨q, b, 1⟩, 1, 2⟩
  let dst (b : Nat) : DecoderWindow := ⟨⟨q, 0, 4+b⟩, 0, 3⟩
  intro rear front
  let b : Fin 2 := ⟨front % 2, Nat.mod_lt _ (by decide)⟩
  have h := DecoderWindow.runToMatch_sound (checked b) (front / 2) rear
  have start : facing q false (2 * rear) (2 * front + 1) = (src b).embed (front / 2) rear := by
    simp [facing, DecoderWindow.embed, src, b] <;> omega
  have stop : facing q false (2 * (2 * rear + 1)) front = (dst b).embed (front / 2) rear := by
    simp [facing, DecoderWindow.embed, dst, b] <;> omega
  rw [start, stop]
  exact h

end OpenTuring.Machine.Tape
