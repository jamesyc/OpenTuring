module
public import Berkeley_279.Machine.Reflection
public import OpenTuring.Machine.Tape.CarrySlide
@[expose] public section

open Berkeley_279.Machine

namespace Berkeley_279.Native
open OpenTuring.Machine.Packed

export OpenTuring.Machine.Tape (facing ones ones_push slide_many)

abbrev Slides := OpenTuring.Machine.Tape.Slides mirrorMachine

def straightRows : List (Nat × Bool) :=
  [(5,true), (6,false), (7,true), (8,true), (9,true), (10,true), (11,true), (12,true), (13,true), (14,true), (15,true), (16,true), (17,true), (18,true), (19,true), (20,true), (21,true), (22,true), (23,true), (24,true), (25,true), (26,true), (27,false), (28,false), (44,true)]

theorem checkedStraight : (straightRows.all fun (q,d) =>
    decide (q < 282) && (mirrorMachine.table.lookup (2 * q + 1) == 4*q+2+d.toNat)) = true := by decide +kernel

theorem straight_slide {q : Nat} {d : Bool} (listed : (q,d) ∈ straightRows) :
    Slides q d id 1 := by
  have hr := List.all_eq_true.mp checkedStraight _ listed
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨lt, row⟩ := hr
  exact OpenTuring.Machine.Tape.straight_slide lt row

/-- The five-transition bubble moves one mark past the carried zero. -/
theorem carry_slide : Slides 5 false (fun rear => 2*rear) 5 := by
  apply OpenTuring.Machine.Tape.carry_slide
  decide +kernel

end Berkeley_279.Native
