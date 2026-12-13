module
public import I3_276.Machine.SymbolicTape
public import OpenTuring.Machine.Tape.ModelReplay
@[expose] public section

namespace I3_276.VM.Model

open I3_276.Shared


open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

export OpenTuring.Machine.Tape.Model (pose word code)

theorem straight {q : Nat} {dir : Bool} (listed : (q,dir) ∈ straightRows)
    (n rear front : M) :
    Reaches machine (pose q dir rear (repeatBit true n front))
      (pose q dir (repeatBit true n rear) front) := by
  have h := List.all_eq_true.mp checkedStraight _ listed
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact OpenTuring.Machine.Tape.Model.straight h.1 h.2 n rear front

private theorem carry_one (x y : M) :
    Reaches machine (fromLeft 76 (pushBit true y) (pushBit false x))
      (fromLeft 76 y (pushBit false (pushBit true x))) := by
  rw [fromLeft_pushBit]
  have one := Reaches.step_right (m := machine) (q := 76) (target := 76) (read := true) (write := true)
    (by decide) (by decide +kernel) y (pushBit false x)
  have two := Reaches.step_left (m := machine) (q := 76) (target := 79) (read := false) (write := false)
    (by decide) (by decide +kernel) (pushBit true y) x
  have three := Reaches.step_right (m := machine) (q := 79) (target := 68) (read := true) (write := true)
    (by decide) (by decide +kernel) y (pushBit false x)
  have four := Reaches.step_left (m := machine) (q := 68) (target := 72) (read := false) (write := true)
    (by decide) (by decide +kernel) (pushBit true y) x
  have five := Reaches.step_left (m := machine) (q := 72) (target := 76) (read := true) (write := false)
    (by decide) (by decide +kernel) y (pushBit true x)
  rw [fromLeft_pushBit] at two four
  exact one.trans (two.trans (three.trans (four.trans five)))

theorem carry (n x y : M) :
    Reaches machine (fromLeft 76 (repeatBit true n y) (pushBit false x))
      (fromLeft 76 y (pushBit false (repeatBit true n x))) :=
  OpenTuring.Machine.Tape.Model.carry carry_one n x y

end I3_276.VM.Model
