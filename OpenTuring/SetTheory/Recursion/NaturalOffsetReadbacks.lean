module
public import OpenTuring.SetTheory.Recursion.NaturalOffsets

/-! Exact signed shifts between fixed finite offsets from an arbitrary
internal natural base. Only the offset equation is external arithmetic;
the base and the resulting positions range over the full internal omega. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalOffsets
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem shift_fixed (base : N) (source target : Nat) (offset : Int)
    (equation : source + offset.toNat = target + (-offset).toNat)
    (available : (-offset).toNat ≤ source) :
    shift offset (base+(source : N)).val = (base+(target : N)).val := by
  have allowed : permitted offset (base+(source : N)) :=
    (Nat.cast_le.mpr available).trans (by simp)
  rw [shift_value offset _ allowed]
  apply congrArg (fun n : N => n.val)
  apply add_right_cancel (b := ((-offset).toNat : N))
  rw [move_equation offset _ allowed]
  have castEquation : (source : N)+(offset.toNat : N) = (target : N)+((-offset).toNat : N) := by
    simpa only [Nat.cast_add] using congrArg (fun n : Nat => (n : N)) equation
  simpa only [add_assoc] using congrArg (fun n : N => base+n) castEquation

theorem shift_fixed_of_int (base : N) (source target : Nat) (offset : Int)
    (equation : (target : Int) = (source : Int)+offset) :
    shift offset (base+(source : N)).val = (base+(target : N)).val := by
  apply shift_fixed base source target offset <;> omega

end OpenTuring.SetTheory.Recursion.NaturalOffsets
