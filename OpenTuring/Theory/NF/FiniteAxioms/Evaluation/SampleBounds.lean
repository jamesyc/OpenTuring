module
public import OpenTuring.SetTheory.Recursion.NaturalWindowAvailability
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
import Mathlib.Tactic.Ring

/-! Arithmetic for the fixed finite evaluation windows. These bounds
hold in the represented full omega, including every nonstandard cutoff. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem val_add_one)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem affine_lt (cutoff : N) {first second left right : Nat}
    (coefficient : first ≤ second) (constant : left < right) :
    (first : N)*cutoff+(left : N) < (second : N)*cutoff+(right : N) := by
  have multiplied : (first : N)*cutoff ≤ (second : N)*cutoff :=
    _root_.mul_le_mul_left (Nat.cast_le.mpr coefficient) cutoff
  apply (NaturalWindows.add_on_right multiplied (left : N)).trans_lt
  simpa only [add_comm] using Arithmetic.add_lt_add (left : N) (right : N)
    ((second : N)*cutoff) (Nat.cast_lt.mpr constant)

theorem radius_ge_six (cutoff : N) : 6 ≤ 5*cutoff+6 := by simp

theorem sampleLength_eq (cutoff : N) : 2*(5*cutoff+6)+3 = 10*cutoff+15 := by ring

theorem tail_successor (cutoff : N) : succ (10*cutoff+14).val = (10*cutoff+15).val := by
  rw [←val_add_one]
  congr 1
  have literal : (14 : N)+1 = 15 := by norm_num
  rw [add_assoc,literal]

theorem window_end (cutoff : N) :
    ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ succ (10*cutoff+14).val := by
  rw [tail_successor]
  apply (lt_iff_mem _ _).mp
  rw [show (5*cutoff+6)+1+(5*cutoff+6) = 10*cutoff+13 by ring]
  exact affine_lt cutoff (by decide) (by decide)

theorem lower_end (cutoff : N) : (5*cutoff+6+3).val ∈ succ (10*cutoff+14).val := by
  rw [tail_successor]
  apply (lt_iff_mem _ _).mp
  rw [show 5*cutoff+6+3 = 5*cutoff+9 by ring]
  exact affine_lt cutoff (by decide) (by decide)

theorem upper_end (cutoff : N) : ((5*cutoff+6)+1+3).val ∈ succ (10*cutoff+14).val := by
  rw [tail_successor]
  apply (lt_iff_mem _ _).mp
  rw [show (5*cutoff+6)+1+3 = 5*cutoff+10 by ring]
  exact affine_lt cutoff (by decide) (by decide)

theorem middle_window_end (radius center : N) (bounded : center ≤ 2*radius+5) :
    center+radius < 3*radius+6 := by
  have left := NaturalWindows.add_on_right bounded radius
  have normalized : (2*radius+5)+radius = 3*radius+5 := by ring
  rw [normalized] at left
  apply left.trans_lt
  have literal : (5 : N)+1 = 6 := by norm_num
  simpa only [add_assoc,literal] using (lt_add_one (3*radius+5))

theorem padded_window_end (radius center : N) (bounded : center ≤ 2*radius+5) :
    center+radius+2 < 3*radius+8 := by
  have strict : center+radius+2 < (3*radius+6)+2 := by
    simpa only [add_comm] using Arithmetic.add_lt_add (center+radius) (3*radius+6) 2
      (middle_window_end radius center bounded)
  simpa only [add_assoc,show (6 : N)+2=8 by norm_num] using strict

theorem enumeration_position {length : N} {sample placement : V}
    (enumeration : OrdinalSample.Enumerates length.val sample placement) {position : N}
    (bounded : position < length) : position.val ∈ lh placement :=
  enumeration.length_eq.symm ▸ (lt_iff_mem position length).mp bounded

theorem enumeration_window {length radius center : N} {sample placement : V}
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (space : radius ≤ center) (endpoint : center+radius < length) :
    NaturalWindows.Agree placement placement radius center center :=
  NaturalWindows.Agree.refl placement radius center
    (enumeration.length_eq.symm ▸ model_mem_omega length) space (enumeration_position enumeration endpoint)

theorem main_window {cutoff center : N} {sample placement : V}
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+6).val sample placement)
    (after : 5*cutoff+6 ≤ center) (before : center ≤ 2*(5*cutoff+6)+5) :
    NaturalWindows.Agree placement placement (5*cutoff+6) center center :=
  enumeration_window enumeration after (middle_window_end _ _ before)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
