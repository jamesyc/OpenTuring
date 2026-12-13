module
import OpenTuring.Logic.Membership.ArithmeticSoundness

open OpenTuring.Logic.Membership

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Basic OpenTuring.Theory.I3.NamedModels
  OpenTuring.SetTheory.Arithmetic.Internal

open OpenTuring.Logic.Membership

example {S : Type v} (reading : ArithmeticReading S) {base extension : Theory}
    (included : ∀ p, base p → extension p) {φ : S} {ψ : Formula}
    (represented : reading.Represents base φ ψ) :
    reading.Represents extension φ ψ :=
  ArithmeticReading.Represents.extension reading base represented included

-- This reading uses a different assignment type and does not require an internal omega.
private def direct : ArithmeticReading Unit where
  closed _ := True
  standard _ _ := True
  Assignment V _ := V
  internal := fun _ {_V} {_E} _ => True

example (V : Type u) (E : V → V → Prop) : direct.Assignment V E = V := rfl
