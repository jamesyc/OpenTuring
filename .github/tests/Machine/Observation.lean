module
import OpenTuring.SetTheory.BinaryObservation

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms OpenTuring.Theory.I3.NamedModels

open OpenTuring.SetTheory.Arithmetic OpenTuring.Machine.Binary OpenTuring.SetTheory.Standard
open OpenTuring.Logic.FirstOrder

namespace ObservationCheck

private def labels : StateEncoding Bool where
  states := [true, false]
  covers q := by cases q <;> decide
  code := fun q => if q then 7 else 0
  injective := by intro q p h; cases q <;> cases p <;> simp_all

private def table : Transition Bool
  | false, true => some ⟨true, .right, true⟩
  | _, _ => none

private def start : Zipper Bool := ⟨false, 5, [true], true, []⟩
private def observed : Zipper Bool := ⟨true, 6, [true, true], false, []⟩

/-- Observe both a state and the new left stack after a transition from a nonblank tape. -/
private def endpoint : Observation := fun c =>
  (Observation.atState labels true c).both (ScopedFormula.numeral 3 c.left)

example (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservationSentence labels table start endpoint).formula valuation ↔
      ∃ n c, OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step table) start.project n = some c ∧
        c.state = true ∧ TapeEncoding.packHalf c.tape.left = 3 := by
  rw [eval_binaryObservationSentence_iff_execute labels table start endpoint valuation _
    ((Observation.reads_atState labels true).both (Observation.reads_left 3))]
  have numeral (x : ZFSet.{0}) : Numeral memSet 3 x ↔ x = OpenTuring.SetTheory.Standard.natSet 3 :=
    ⟨numeral_eq, by rintro rfl; exact numeral_natSet _⟩
  simp only [stateObservation_iff, numeral]
  simp only [encodeConfiguration, natSet_injective.eq_iff]

private def continuing : Transition Bool := fun q b =>
  if q then some ⟨false, .left, false⟩ else table q b

/-- The observed state can still take another transition. -/
example (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservationSentence labels continuing start (Observation.atState labels true)).formula valuation := by
  rw [eval_binaryObservationSentence_iff_execute _ _ _ _ _ _ (Observation.reads_atState labels true)]
  simp only [stateObservation_iff]
  exact
    ⟨1, observed.project, rfl, rfl⟩

example : (Zipper.step continuing observed).isSome = true := rfl

end ObservationCheck
