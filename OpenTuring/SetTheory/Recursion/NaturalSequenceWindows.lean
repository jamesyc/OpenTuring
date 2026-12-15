module
public import OpenTuring.SetTheory.Recursion.NaturalSequenceSlices
import Mathlib.Tactic.Ring

/-! Actual centered windows with two further positions. The window is
a consecutive represented slice, and the translated interval equality is
proved from its graph rather than assumed as an evaluation interface. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalSequence
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def window (sequence : V) (radius center : N) : V :=
  slice sequence (center-radius).val (2*radius+3).val

theorem window_center (radius center : N) (space : radius ≤ center) : center-radius+radius = center :=
  Arithmetic.sub_add_self_of_le space

theorem window_count (radius center : N) (space : radius ≤ center) :
    (center-radius)+(2*radius+3) = center+radius+3 := by
  calc
    (center-radius)+(2*radius+3) = ((center-radius)+radius)+radius+3 := by ring
    _ = center+radius+3 := by rw [window_center radius center space]

theorem window_fits {total radius center : N} (space : radius ≤ center)
    (endpoint : center+radius+3 ≤ total) : (center-radius)+(2*radius+3) ≤ total := by
  rwa [window_count radius center space]

theorem window_length (sequence : V) (radius center : N) :
    lh (window sequence radius center) = (2*radius+3).val :=
  slice_length sequence (center-radius).val (IsOrdinal.nat (model_mem_omega _))

theorem window_range_subset {total : N} {sample sequence : V}
    (enumeration : OrdinalSample.Enumerates total.val sample sequence) {radius center : N}
    (space : radius ≤ center) (endpoint : center+radius+3 ≤ total) :
    range (window sequence radius center) ⊆ sample :=
  slice_range_subset enumeration _ _ (window_fits space endpoint)

theorem window_enumerates {total : N} {sample sequence : V}
    (enumeration : OrdinalSample.Enumerates total.val sample sequence) {radius center : N}
    (space : radius ≤ center) (endpoint : center+radius+3 ≤ total) :
    OrdinalSample.Enumerates (2*radius+3).val (range (window sequence radius center))
      (window sequence radius center) :=
  slice_enumerates enumeration _ _ (window_fits space endpoint)

theorem window_agrees {total : N} {sequence : V} (length : lh sequence = total.val)
    {radius center : N} (space : radius ≤ center) (endpoint : center+radius+3 ≤ total) :
    NaturalWindows.Agree sequence (window sequence radius center) radius center radius := by
  have inside : radius+radius < 2*radius+3 := by
    rw [show radius+radius = 2*radius by ring]
    simpa only [add_zero] using add_left_strict (2*radius) (by norm_num : (0 : N) < 3)
  have agreement := slice_agrees sequence total (center-radius) (2*radius+3) radius radius
    length (window_fits space endpoint) (le_refl _) inside
  simpa only [window,window_center radius center space] using agreement

end OpenTuring.SetTheory.Recursion.NaturalSequence
