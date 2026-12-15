module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndexLocality
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalSampleTables
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
public import OpenTuring.SetTheory.Classes.TransitiveClassOrdinalSamples
public import OpenTuring.SetTheory.Recursion.NaturalSequenceWindows

/-! Admitted canonical names agree at actual consecutive windows of
homogeneous increasing placements. The windows and their second-colour
table entries are constructed in the inner model, and ambient homogeneity
is applied only to their actual represented samples. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem named_indices_of_homogeneous_windows {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (localAlgebra : LocalEvaluation.LocalAlgebra Point)
    (members : Point → Point → Point → Point) (membersDefined : ℒₛₑₜ-function₃[Point] members)
    (cutoff : N) {admission : A} {dividing : Point} {homogeneous : V}
    {leftSample rightSample left right : Point} (leftLength rightLength center other term object : N)
    (admissionReading : ∀ entry : Point, square.square.rel admission dividing.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff.val dividing)
    (constant : square.AdmittedHomogeneity admission (10*cutoff+15).val.val dividing.val
      (sampleTableGraph order localAlgebra members membersDefined (℘ (top : Point))
        (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val homogeneous)
    (leftEnumeration : OrdinalSample.Enumerates leftLength.val leftSample left)
    (rightEnumeration : OrdinalSample.Enumerates rightLength.val rightSample right)
    (leftSub : OpenTuring.SetTheory.Membership.Subset square.mem leftSample.val homogeneous)
    (rightSub : OpenTuring.SetTheory.Membership.Subset square.mem rightSample.val homogeneous)
    (leftBelow : leftSample ⊆ (top : Point)) (rightBelow : rightSample ⊆ (top : Point))
    (leftSpace : 5*cutoff+6 ≤ center) (rightSpace : 5*cutoff+6 ≤ other)
    (leftEnd : center+(5*cutoff+6)+3 ≤ leftLength)
    (rightEnd : other+(5*cutoff+6)+3 ≤ rightLength)
    (termBound : term < cutoff) (objectBound : object < cutoff)
    (inside : InternalEvaluation.eval localAlgebra left term.val center.val ∈
      memberSet localAlgebra members left object.val center.val)
    (admittedIndex : CanonicalEnumeration.index order
      (memberSet localAlgebra members left object.val center.val)
      (InternalEvaluation.eval localAlgebra left term.val center.val) ∈
      CanonicalAdmission.indexBound ladder dividing) :
    InternalEvaluation.eval localAlgebra right term.val other.val ∈
      memberSet localAlgebra members right object.val other.val ∧
    CanonicalEnumeration.index order (memberSet localAlgebra members left object.val center.val)
      (InternalEvaluation.eval localAlgebra left term.val center.val) =
      CanonicalEnumeration.index order (memberSet localAlgebra members right object.val other.val)
        (InternalEvaluation.eval localAlgebra right term.val other.val) := by
  let radius : N := 5*cutoff+6
  let leftWindow := NaturalSequence.window left radius center
  let rightWindow := NaturalSequence.window right radius other
  have leftEnum := NaturalSequence.window_enumerates leftEnumeration leftSpace leftEnd
  have rightEnum := NaturalSequence.window_enumerates rightEnumeration rightSpace rightEnd
  have leftRange : range leftWindow ⊆ leftSample := NaturalSequence.window_range_subset leftEnumeration leftSpace leftEnd
  have rightRange : range rightWindow ⊆ rightSample := NaturalSequence.window_range_subset rightEnumeration rightSpace rightEnd
  have leftWindowSub : OpenTuring.SetTheory.Membership.Subset square.mem (range leftWindow).val homogeneous := by
    intro point contains
    have native := (readsMembership point _).mp contains
    let object : Point := ⟨point,TransitiveClass.mem (range leftWindow).property native⟩
    exact leftSub point ((readsMembership point leftSample.val).mpr (leftRange object native))
  have rightWindowSub : OpenTuring.SetTheory.Membership.Subset square.mem (range rightWindow).val homogeneous := by
    intro point contains
    have native := (readsMembership point _).mp contains
    let object : Point := ⟨point,TransitiveClass.mem (range rightWindow).property native⟩
    exact rightSub point ((readsMembership point rightSample.val).mpr (rightRange object native))
  have lengthEq : (2*radius+3).val = (10*cutoff+15).val :=
    congrArg OpenTuring.FirstOrder.DirectTranslation.Model.val (SampleBounds.sampleLength_eq cutoff)
  have windowConstant : square.AdmittedHomogeneity admission (2*radius+3).val.val dividing.val
      (sampleTableGraph order localAlgebra members membersDefined (℘ (top : Point))
        (2*radius+3).val cutoff.val radius.val).val homogeneous := by
    simpa only [lengthEq] using constant
  have same : ∀ entry ∈ CanonicalAdmission.bound ladder cutoff.val dividing,
      entry ∈ table order localAlgebra members membersDefined leftWindow cutoff.val radius.val ↔
      entry ∈ table order localAlgebra members membersDefined rightWindow cutoff.val radius.val :=
    tables_agree_of_outer_homogeneous square readsMembership ladder localAlgebra members membersDefined
      admissionReading windowConstant
      (mem_power_iff.mpr fun point contains => leftBelow point (leftRange point contains))
      (mem_power_iff.mpr fun point contains => rightBelow point (rightRange point contains))
      leftWindowSub rightWindowSub
      (square.orderType_of_increasing_enumeration readsMembership (TransitiveClass.ordinalSample_val leftEnum))
      (square.orderType_of_increasing_enumeration readsMembership (TransitiveClass.ordinalSample_val rightEnum))
      leftEnum rightEnum
  have leftAgreement := NaturalSequence.window_agrees leftEnumeration.length_eq leftSpace leftEnd
  have rightAgreement := NaturalSequence.window_agrees rightEnumeration.length_eq rightSpace rightEnd
  have leftSet := memberSet_local localAlgebra members leftAgreement objectBound.le
  have rightSet := memberSet_local localAlgebra members rightAgreement objectBound.le
  have leftValue := InternalAtoms.term_at_center_agrees localAlgebra leftAgreement termBound.le
  have rightValue := InternalAtoms.term_at_center_agrees localAlgebra rightAgreement termBound.le
  have leftIndex := namedIndex_local order localAlgebra members leftAgreement termBound.le objectBound.le
  have rightIndex := namedIndex_local order localAlgebra members rightAgreement termBound.le objectBound.le
  have readback := named_index_of_bound_agreement ladder localAlgebra members membersDefined same
    ((lt_iff_mem term cutoff).mp termBound) ((lt_iff_mem object cutoff).mp objectBound)
    (by rwa [←leftSet,←leftValue]) (by rwa [←leftIndex])
  refine ⟨?_,leftIndex.trans (readback.2.symm.trans rightIndex.symm)⟩
  rw [rightSet,rightValue]
  exact readback.1

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
