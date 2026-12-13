module
public import I3_276.Literal
public import OpenTuring.Machine.Tape.UnaryScan
public import OpenTuring.Machine.DecoderWindow
@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276.VM
open OpenTuring.Machine.Packed

export OpenTuring.Machine.Tape (facing ones ones_push slide_many)

abbrev Slides := OpenTuring.Machine.Tape.Slides machine

def straightRows : List (Nat × Bool) :=
  [(10,true),(14,true),(18,true),(19,true),(22,true),(23,true),(25,true),
   (28,true),(30,true),(31,true),(34,true),(36,true),(37,true),(42,true),
   (43,true),(44,true),(45,true),(48,true),(51,true),(52,true),(56,true),
   (57,true),(58,true),(62,true),(63,true),(71,false),(75,false),(83,false)]

theorem checkedStraight : (straightRows.all fun (q,d) =>
    decide (q < 276) && (machine.table.lookup (2 * q + 1) == 4*q+2+d.toNat)) = true := by decide +kernel

theorem straight_slide {q : Nat} {d : Bool} (listed : (q,d) ∈ straightRows) :
    Slides q d id 1 := by
  have hr := List.all_eq_true.mp checkedStraight _ listed
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨lt, row⟩ := hr
  exact OpenTuring.Machine.Tape.straight_slide lt row

theorem carry_slide : Slides 76 false (fun rear => 2*rear) 5 := by
  let src (b : Nat) : DecoderWindow := ⟨⟨76, b, 1⟩, 1, 2⟩
  let dst (b : Nat) : DecoderWindow := ⟨⟨76, 0, 4+b⟩, 0, 3⟩
  have checked (b : Fin 2) :
      DecoderWindow.runToMatch machine (dst b) 5 (src b) = some 5 := by
    revert b
    decide +kernel
  intro rear front
  let b : Fin 2 := ⟨front % 2, Nat.mod_lt _ (by decide)⟩
  have h := DecoderWindow.runToMatch_sound (checked b) (front / 2) rear
  have start : facing 76 false (2 * rear) (2 * front + 1) = (src b).embed (front / 2) rear := by
    simp [facing, DecoderWindow.embed, src, b] <;> omega
  have stop : facing 76 false (2 * (2 * rear + 1)) front = (dst b).embed (front / 2) rear := by
    simp [facing, DecoderWindow.embed, dst, b] <;> omega
  rw [start, stop]
  exact h

end I3_276.VM
