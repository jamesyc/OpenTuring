module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstSampleColorsInClass
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
public import OpenTuring.SetTheory.Recursion.NaturalSequenceWindows

/-! Actual consecutive windows of good increasing placements have the
same bounded truth set. This combines represented slicing, translated
locality and the actual first-color graph's ambient homogeneity. -/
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

theorem truthSets_eq_of_homogeneous_windows {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (membership : Point → Point → Point → Point → Prop) (membershipDefined : ℒₛₑₜ-relation₄[Point] membership)
    (cutoff : N) {homogeneous : V} {leftSample rightSample left right : Point}
    (leftLength rightLength center other : N)
    (constant : square.FiniteHomogeneity (10*cutoff+15).val.val (firstPalette cutoff.val).val
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined
        (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val homogeneous)
    (leftEnumeration : OrdinalSample.Enumerates leftLength.val leftSample left)
    (rightEnumeration : OrdinalSample.Enumerates rightLength.val rightSample right)
    (leftSub : OpenTuring.SetTheory.Membership.Subset square.mem leftSample.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset square.mem rightSample.val homogeneous)
    (leftBelow : leftSample ⊆ (top : Point)) (rightBelow : rightSample ⊆ (top : Point))
    (leftSpace : 5*cutoff+6 ≤ center) (rightSpace : 5*cutoff+6 ≤ other)
    (leftEnd : center+(5*cutoff+6)+3 ≤ leftLength)
    (rightEnd : other+(5*cutoff+6)+3 ≤ rightLength) :
    InternalAtoms.truthSet localAlgebra membership membershipDefined left cutoff.val center.val =
      InternalAtoms.truthSet localAlgebra membership membershipDefined right cutoff.val other.val := by
  let radius : N := 5*cutoff+6
  let leftWindow := NaturalSequence.window left radius center
  let rightWindow := NaturalSequence.window right radius other
  have leftEnum := NaturalSequence.window_enumerates leftEnumeration leftSpace leftEnd
  have rightEnum := NaturalSequence.window_enumerates rightEnumeration rightSpace rightEnd
  have leftRange : range leftWindow ⊆ leftSample := NaturalSequence.window_range_subset leftEnumeration leftSpace leftEnd
  have rightRange : range rightWindow ⊆ rightSample := NaturalSequence.window_range_subset rightEnumeration rightSpace rightEnd
  have leftWindowSub : OpenTuring.SetTheory.Membership.Subset square.mem (range leftWindow).val homogeneous := by
    intro object member
    have native := (readsMembership object _).mp member
    let point : Point := ⟨object,TransitiveClass.mem (range leftWindow).property native⟩
    exact leftSub object ((readsMembership object leftSample.val).mpr (leftRange point native))
  have rightWindowSub : OpenTuring.SetTheory.Membership.Subset square.mem (range rightWindow).val homogeneous := by
    intro object member
    have native := (readsMembership object _).mp member
    let point : Point := ⟨object,TransitiveClass.mem (range rightWindow).property native⟩
    exact rightSub object ((readsMembership object rightSample.val).mpr (rightRange point native))
  have lengthEq : (2*radius+3).val = (10*cutoff+15).val :=
    congrArg OpenTuring.FirstOrder.DirectTranslation.Model.val (SampleBounds.sampleLength_eq cutoff)
  have windowConstant : square.FiniteHomogeneity (2*radius+3).val.val (firstPalette cutoff.val).val
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined
        (℘ (top : Point)) (2*radius+3).val cutoff.val radius.val).val homogeneous := by
    simpa only [lengthEq] using constant
  have colors := firstColors_of_ambient_homogeneous ladder top square readsMembership localAlgebra membership membershipDefined
    windowConstant (mem_power_iff.mpr (fun point member => leftBelow point (leftRange point member)))
    (mem_power_iff.mpr (fun point member => rightBelow point (rightRange point member)))
    leftWindowSub rightWindowSub leftEnum rightEnum
  have windows := firstColor_truth ladder top localAlgebra membership membershipDefined colors
  have leftLocal := InternalAtoms.truthSet_local localAlgebra membership membershipDefined (cutoff := cutoff)
    (NaturalSequence.window_agrees leftEnumeration.length_eq leftSpace leftEnd)
  have rightLocal := InternalAtoms.truthSet_local localAlgebra membership membershipDefined (cutoff := cutoff)
    (NaturalSequence.window_agrees rightEnumeration.length_eq rightSpace rightEnd)
  exact leftLocal.trans (windows.trans rightLocal.symm)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
