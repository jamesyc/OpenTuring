module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousWindows
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowTruth

/-! The actual common truth set on the first 3R+6 entries of an
increasing homogeneous placement with two further entries. Every center
from R through 2R+5 is compared through a constructed consecutive sample. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

noncomputable def mainPlacement (full : Point) (cutoff : N) : Point :=
  NaturalSequence.slice full (0 : N).val (3*(5*cutoff+6)+6).val

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem mainPlacement_enumerates {fullSample full : Point} (cutoff : N)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full) :
    OrdinalSample.Enumerates (3*(5*cutoff+6)+6).val (range (mainPlacement full cutoff)) (mainPlacement full cutoff) :=
  NaturalSequence.slice_enumerates enumeration 0 (3*(5*cutoff+6)+6)
    (by simpa only [zero_add,Nat.cast_ofNat] using (SampleBounds.affine_lt (5*cutoff+6) (by decide) (by decide) :
      (3 : N)*(5*cutoff+6)+6 < 3*(5*cutoff+6)+8).le)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem mainPlacement_subset {fullSample full : Point} (cutoff : N)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full) :
    range (mainPlacement full cutoff) ⊆ fullSample :=
  NaturalSequence.slice_range_subset enumeration 0 (3*(5*cutoff+6)+6)
    (by simpa only [zero_add,Nat.cast_ofNat] using (SampleBounds.affine_lt (5*cutoff+6) (by decide) (by decide) :
      (3 : N)*(5*cutoff+6)+6 < 3*(5*cutoff+6)+8).le)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem mainPlacement_agrees {fullSample full : Point} (cutoff center : N)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full)
    (after : 5*cutoff+6 ≤ center) (before : center ≤ 2*(5*cutoff+6)+5) :
    NaturalWindows.Agree full (mainPlacement full cutoff) (5*cutoff+6) center center := by
  have agreement := NaturalSequence.slice_agrees full (3*(5*cutoff+6)+8) 0 (3*(5*cutoff+6)+6)
    (5*cutoff+6) center enumeration.length_eq
    (by simpa only [zero_add,Nat.cast_ofNat] using (SampleBounds.affine_lt (5*cutoff+6) (by decide) (by decide) :
      (3 : N)*(5*cutoff+6)+6 < 3*(5*cutoff+6)+8).le)
    after (SampleBounds.middle_window_end _ _ before)
  simpa only [mainPlacement,zero_add] using agreement

theorem main_window_truth {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (membership : Point → Point → Point → Point → Prop) (membershipDefined : ℒₛₑₜ-relation₄[Point] membership)
    (cutoff : N) {homogeneous : V} {sample full : Point}
    (constant : square.FiniteHomogeneity (10*cutoff+15).val.val (firstPalette cutoff.val).val
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined
        (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val homogeneous)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val sample full)
    (inHomogeneous : OpenTuring.SetTheory.Membership.Subset square.mem sample.val homogeneous)
    (below : sample ⊆ (top : Point)) :
    WindowTruth localAlgebra membership (mainPlacement full cutoff) cutoff (5*cutoff+6) (2*(5*cutoff+6)+5)
      (fun atom => atom.val ∈ InternalAtoms.truthSet localAlgebra membership membershipDefined
        (mainPlacement full cutoff) cutoff.val (5*cutoff+6).val) := by
  let radius : N := 5*cutoff+6
  have radiusBefore : radius ≤ 2*radius+5 := by simp [two_mul]
  have available (center : N) (before : center ≤ 2*radius+5) : center+radius+3 ≤ 3*radius+8 := by
    have bound := Arithmetic.succ_le_iff_lt.mpr (SampleBounds.padded_window_end radius center before)
    simpa only [add_assoc,show (2 : N)+1=3 by norm_num] using bound
  apply WindowTruth.of_truthSets membershipDefined
    (InternalAtoms.truthSet localAlgebra membership membershipDefined (mainPlacement full cutoff) cutoff.val radius.val)
  intro center after before
  have same := truthSets_eq_of_homogeneous_windows ladder top square readsMembership
    localAlgebra membership membershipDefined cutoff (3*radius+8) (3*radius+8) radius center constant
    enumeration enumeration inHomogeneous inHomogeneous below below (le_refl _) after
    (available radius radiusBefore) (available center before)
  have firstLocal := InternalAtoms.truthSet_local localAlgebra membership membershipDefined (cutoff := cutoff)
    (mainPlacement_agrees cutoff radius enumeration (le_refl _) radiusBefore)
  have secondLocal := InternalAtoms.truthSet_local localAlgebra membership membershipDefined (cutoff := cutoff)
    (mainPlacement_agrees cutoff center enumeration after before)
  exact firstLocal.symm.trans (same.trans secondLocal)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
