module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstSampleColors
public import OpenTuring.SetTheory.Classes.TransitiveClassHomogeneity
public import OpenTuring.SetTheory.Classes.TransitiveClassOrdinalSamples

/-! Read the actual inner-model first-colour graph in an ambient
homogeneous set. Neither homogeneous sets nor their class parameters
are required to belong to the inner model. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem firstColors_of_ambient_homogeneous {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (membership : Point → Point → Point → Point → Prop) (membershipDefined : ℒₛₑₜ-relation₄[Point] membership)
    {samples length cutoff center left right leftPlacement rightPlacement : Point} {homogeneous : V}
    (constant : square.FiniteHomogeneity length.val (firstPalette cutoff).val
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center).val homogeneous)
    (leftInside : left ∈ samples) (rightInside : right ∈ samples)
    (leftSub : OpenTuring.SetTheory.Membership.Subset square.mem left.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset square.mem right.val homogeneous)
    (leftEnumeration : OrdinalSample.Enumerates length left leftPlacement)
    (rightEnumeration : OrdinalSample.Enumerates length right rightPlacement) :
    firstColor ladder top localAlgebra membership membershipDefined leftPlacement cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined rightPlacement cutoff center := by
  have same := square.transitiveClass_finiteHomogeneity_values readsMembership constant leftSub rightSub
    (square.orderType_of_increasing_enumeration readsMembership (TransitiveClass.ordinalSample_val leftEnumeration))
    (square.orderType_of_increasing_enumeration readsMembership (TransitiveClass.ordinalSample_val rightEnumeration))
    (firstSampleColorGraph_entry ladder top localAlgebra membership membershipDefined leftInside)
    (firstSampleColor_mem ladder top localAlgebra membership membershipDefined length left cutoff center)
    (firstSampleColorGraph_entry ladder top localAlgebra membership membershipDefined rightInside)
    (firstSampleColor_mem ladder top localAlgebra membership membershipDefined length right cutoff center)
  simpa only [firstSampleColor_eq ladder top localAlgebra membership membershipDefined leftEnumeration,
    firstSampleColor_eq ladder top localAlgebra membership membershipDefined rightEnumeration] using same

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
