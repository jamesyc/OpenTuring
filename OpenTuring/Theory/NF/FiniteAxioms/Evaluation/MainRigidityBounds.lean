module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
public import OpenTuring.SetTheory.Supported.ReversedPositions
import Mathlib.Tactic.Ring

/-! Endpoint arithmetic for both actual consecutive rigidity descents.
The radius and all positions are elements of the full internal omega. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MainRigidityBounds
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Supported
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem lower_add (radius : N) (large : 6 ≤ radius) {amount : Nat} (positive : 1 ≤ amount) :
    (2*radius-1)+(amount : N) = 2*radius+((amount-1 : Nat) : N) := by
  have oneBefore : (1 : N) ≤ 2*radius :=
    (show (1 : N) ≤ 6 by norm_num).trans (large.trans (by simp [two_mul]))
  have numeral : (amount : N) = 1+((amount-1 : Nat) : N) := by
    rw [←Nat.cast_one,←Nat.cast_add,Nat.add_sub_of_le positive]
  rw [numeral,←add_assoc,Arithmetic.sub_add_self_of_le oneBefore]

theorem upper_space (radius : N) (large : 6 ≤ radius) : 5+((radius+2)+3) ≤ 2*radius+4 := by
  convert NaturalWindows.add_on_left large (radius+4) using 1 <;> ring

theorem lower_space (radius : N) (large : 6 ≤ radius) : 5+((radius+1)+3) ≤ (2*radius-1)+4 := by
  have shifted : (2*radius-1)+4 = 2*radius+3 := by
    simpa only [show (4-1 : Nat)=3 from rfl,Nat.cast_ofNat] using lower_add radius large (amount := 4) (by decide)
  rw [shifted]
  convert NaturalWindows.add_on_left large (radius+3) using 1 <;> ring

theorem upper_padding (radius : N) (large : 6 ≤ radius) : 2*radius+8 < 3*radius+6 := by
  have before : (2 : N) < radius := (show (2 : N) < 6 by norm_num).trans_le large
  convert Arithmetic.add_lt_add 2 radius (2*radius+6) before using 1 <;> ring

theorem lower_padding (radius : N) (large : 6 ≤ radius) : (2*radius-1)+8 < 3*radius+6 := by
  have shifted : (2*radius-1)+8 = 2*radius+7 := by
    simpa only [show (8-1 : Nat)=7 from rfl,Nat.cast_ofNat] using lower_add radius large (amount := 8) (by decide)
  rw [shifted]
  have before : (1 : N) < radius := (show (1 : N) < 6 by norm_num).trans_le large
  convert Arithmetic.add_lt_add 1 radius (2*radius+6) before using 1 <;> ring

theorem upper_start (radius : N) : radius+(radius+2) ≤ 2*radius+4 := by
  convert NaturalWindows.add_on_left (by norm_num : (2 : N) ≤ 4) (2*radius) using 1; ring

theorem upper_end (radius : N) : 2*radius+4 ≤ 2*radius+5 :=
  NaturalWindows.add_on_left (by norm_num : (4 : N) ≤ 5) _

theorem lower_start (radius : N) (large : 6 ≤ radius) : radius+(radius+1) ≤ (2*radius-1)+4 := by
  have shifted : (2*radius-1)+4 = 2*radius+3 := by
    simpa only [show (4-1 : Nat)=3 from rfl,Nat.cast_ofNat] using lower_add radius large (amount := 4) (by decide)
  rw [shifted]
  convert NaturalWindows.add_on_left (by norm_num : (1 : N) ≤ 3) (2*radius) using 1; ring

theorem lower_end (radius : N) (large : 6 ≤ radius) : (2*radius-1)+4 ≤ 2*radius+5 := by
  have shifted : (2*radius-1)+4 = 2*radius+3 := by
    simpa only [show (4-1 : Nat)=3 from rfl,Nat.cast_ofNat] using lower_add radius large (amount := 4) (by decide)
  rw [shifted]
  exact NaturalWindows.add_on_left (by norm_num : (3 : N) ≤ 5) _

theorem upper_marker (radius : N) : (2*radius+4)-((radius+2)+2) = radius := by
  apply Arithmetic.sub_remove_left
  ring

theorem lower_marker (radius : N) (large : 6 ≤ radius) : ((2*radius-1)+4)-((radius+1)+2) = radius := by
  have shifted : (2*radius-1)+4 = 2*radius+3 := by
    simpa only [show (4-1 : Nat)=3 from rfl,Nat.cast_ofNat] using lower_add radius large (amount := 4) (by decide)
  rw [shifted]
  apply Arithmetic.sub_remove_left
  ring

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MainRigidityBounds
