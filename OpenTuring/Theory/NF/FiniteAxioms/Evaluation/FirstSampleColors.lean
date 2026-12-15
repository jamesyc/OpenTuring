module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstColors
public import OpenTuring.SetTheory.Classes.OrdinalSampleEnumerations
public import OpenTuring.SetTheory.Classes.PreparationSyntax

/-! First colours on the actual finite sample sets used by preparation.
Each sample is read through its unique increasing represented sequence.
The colouring graph is defined on any set of samples, including the full
powerset of the preparation height. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def firstSampleColor (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (length sample cutoff center : V) : V :=
  firstColor ladder top localAlgebra membership membershipDefined
    (OrdinalSample.enumerate order length sample) cutoff center

theorem firstSampleColor_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership) :
    ℒₛₑₜ-function₄[V] (firstSampleColor ladder top localAlgebra membership membershipDefined) :=
  Language.DefinableFunction₃.comp (hF := firstColor_defined ladder top localAlgebra membership membershipDefined)
    (Language.DefinableFunction₂.comp (hF := OrdinalSample.enumerate_defined order)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)

theorem firstSampleColor_mem (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (length sample cutoff center : V) :
    firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center ∈ firstPalette cutoff :=
  firstColor_mem ladder top localAlgebra membership membershipDefined _ _ _

theorem firstSampleColor_eq (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {length sample placement cutoff center : V} (enumeration : OrdinalSample.Enumerates length sample placement) :
    firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined placement cutoff center := by
  unfold firstSampleColor
  rw [OrdinalSample.enumerate_eq order enumeration]

theorem firstSampleColor_sample_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (length cutoff center : V) :
    ℒₛₑₜ-function₁[V] (fun sample => firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center) :=
  Language.DefinableFunction₄.comp (hF := firstSampleColor_defined ladder top localAlgebra membership membershipDefined)
    (Language.DefinableFunction.const length) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const cutoff) (Language.DefinableFunction.const center)

noncomputable def firstSampleColorGraph (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (samples length cutoff center : V) : V :=
  functionGraphOver samples
    (fun sample => firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center)
    (firstSampleColor_sample_defined ladder top localAlgebra membership membershipDefined length cutoff center)

theorem firstSampleColorGraph_function (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (samples length cutoff center : V) :
    firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center ∈
      firstPalette cutoff ^ samples :=
  functionGraphOver_function samples (firstPalette cutoff) _ _
    (fun sample _ => firstSampleColor_mem ladder top localAlgebra membership membershipDefined length sample cutoff center)

theorem firstSampleColorGraph_value (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {samples length cutoff center sample : V} (inside : sample ∈ samples) :
    value (firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center) sample =
      firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center :=
  functionGraphOver_value samples _ _ inside

theorem firstSampleColorGraph_entry (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {samples length cutoff center sample : V} (inside : sample ∈ samples) :
    (⟨sample,firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center⟩ₖ : V) ∈
      firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center := by
  have edge := function_value_entry
    (firstSampleColorGraph_function ladder top localAlgebra membership membershipDefined samples length cutoff center) inside
  rwa [firstSampleColorGraph_value ladder top localAlgebra membership membershipDefined inside] at edge

theorem firstColors_of_homogeneous {A : Type u} {M : Algebra A} (context : SquareContext M V)
    (readsMembership : ∀ x y : V, context.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {samples length cutoff center homogeneous left right leftPlacement rightPlacement : V}
    (constant : context.FiniteHomogeneity length (firstPalette cutoff)
      (firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center) homogeneous)
    (leftInside : left ∈ samples) (rightInside : right ∈ samples)
    (leftSub : OpenTuring.SetTheory.Membership.Subset context.mem left homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset context.mem right homogeneous)
    (leftSize : context.OrderType context.mem left length) (rightSize : context.OrderType context.mem right length)
    (leftEnumeration : OrdinalSample.Enumerates length left leftPlacement)
    (rightEnumeration : OrdinalSample.Enumerates length right rightPlacement) :
    firstColor ladder top localAlgebra membership membershipDefined leftPlacement cutoff center =
      firstColor ladder top localAlgebra membership membershipDefined rightPlacement cutoff center := by
  have memberEq : context.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (readsMembership x y)
  have entries (sample : V) (inside : sample ∈ samples) :
      OpenTuring.SetTheory.Arithmetic.At context.mem
        (firstSampleColorGraph ladder top localAlgebra membership membershipDefined samples length cutoff center) sample
        (firstSampleColor ladder top localAlgebra membership membershipDefined length sample cutoff center) := by
    rw [memberEq,OpenTuring.SetTheory.Arithmetic.at_iff]
    exact firstSampleColorGraph_entry ladder top localAlgebra membership membershipDefined inside
  have same := constant left right _ _ leftSub leftSize rightSub rightSize (entries left leftInside)
    ((readsMembership _ _).mpr (firstSampleColor_mem ladder top localAlgebra membership membershipDefined length left cutoff center))
    (entries right rightInside)
    ((readsMembership _ _).mpr (firstSampleColor_mem ladder top localAlgebra membership membershipDefined length right cutoff center))
  simpa only [firstSampleColor_eq ladder top localAlgebra membership membershipDefined leftEnumeration,
    firstSampleColor_eq ladder top localAlgebra membership membershipDefined rightEnumeration] using same

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
