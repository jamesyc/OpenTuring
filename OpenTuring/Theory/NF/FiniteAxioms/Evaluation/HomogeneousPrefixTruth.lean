module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousMainTruth
import Mathlib.Tactic.Ring

/-! A longer placement in the same first homogeneous set realizes the
same actual bounded truth set as the main placement. The internal prefix
length is unrestricted; the displayed affine bounds provide the windows
needed for canonical-domain propagation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prefix_window_truth {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (membership : Point → Point → Point → Point → Prop) (membershipDefined : ℒₛₑₜ-relation₄[Point] membership)
    (cutoff : N) {homogeneous : V} {sample full prefixSample extended : Point}
    (constant : square.FiniteHomogeneity (10*cutoff+15).val.val (firstPalette cutoff.val).val
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined
        (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val homogeneous)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val sample full)
    (prefixEnumeration : OrdinalSample.Enumerates (5*(5*cutoff+6)+13).val prefixSample extended)
    (inHomogeneous : OpenTuring.SetTheory.Membership.Subset square.mem sample.val homogeneous)
    (prefixIn : OpenTuring.SetTheory.Membership.Subset square.mem prefixSample.val homogeneous)
    (below : sample ⊆ (top : Point)) (prefixBelow : prefixSample ⊆ (top : Point)) :
    WindowTruth localAlgebra membership extended cutoff (5*cutoff+6) (4*(5*cutoff+6)+10)
      (fun atom => atom.val ∈ InternalAtoms.truthSet localAlgebra membership membershipDefined
        (mainPlacement full cutoff) cutoff.val (5*cutoff+6).val) := by
  let radius : N := 5*cutoff+6
  have baselineEnd : radius+radius+3 ≤ 3*radius+8 := by
    rw [show radius+radius+3 = 2*radius+3 by ring]
    exact (SampleBounds.affine_lt radius (by decide) (by decide)).le
  have baselineBefore : radius ≤ 2*radius+5 := by simp [two_mul]
  have baselineLocal := InternalAtoms.truthSet_local localAlgebra membership membershipDefined (cutoff := cutoff)
    (mainPlacement_agrees cutoff radius enumeration (le_refl _) baselineBefore)
  apply WindowTruth.of_truthSets membershipDefined
    (InternalAtoms.truthSet localAlgebra membership membershipDefined (mainPlacement full cutoff) cutoff.val radius.val)
  intro center after before
  have endpoint : center+radius+3 ≤ 5*radius+13 := by
    have before' : center ≤ 4*radius+10 := before
    have bounded := NaturalWindows.add_on_right (NaturalWindows.add_on_right before' radius) 3
    simpa only [show (4*radius+10)+radius+3 = 5*radius+13 by ring] using bounded
  have same := truthSets_eq_of_homogeneous_windows ladder top square readsMembership
    localAlgebra membership membershipDefined cutoff (3*radius+8) (5*radius+13) radius center constant
    enumeration prefixEnumeration inHomogeneous prefixIn below prefixBelow (le_refl _) after baselineEnd endpoint
  exact baselineLocal.symm.trans same

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
