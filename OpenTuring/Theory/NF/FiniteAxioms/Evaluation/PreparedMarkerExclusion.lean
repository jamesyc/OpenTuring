module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstSampleColors
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedFrameContexts
public import OpenTuring.SetTheory.Classes.PreparationFiniteAvoidance
public import OpenTuring.SetTheory.Order.OrdinalSamplePrepend

/-! Marker exclusion from the actual first homogeneous colouring.
The common tail is an internally finite sample from the second prepared
set. Its least marker may vary throughout the internally long initial
segment of the first prepared set. Literal evaluation locality identifies
one finite bad-path set; homogeneity makes its marker bit constant, and
the actual preparation witness forces that bit to be false. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem prepared_marker_paths_absent {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    {host admitted : A} {tailLength table first second dividing tailSample tailPlacement marker : V}
    (cutoff code : N) (below : code < cutoff)
    (prepared : square.PreparationWitness host admitted (ω : V) (succ tailLength) (firstPalette cutoff.val) (top : V)
      (firstSampleColorGraph ladder top (SupportedAlgebra.algebra ladder top)
        (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
        (℘ (top : V)) (succ tailLength) cutoff.val (5*cutoff+6).val) table first second dividing)
    (tailEnumeration : OrdinalSample.Enumerates tailLength tailSample tailPlacement)
    (tailNatural : tailLength ∈ (ω : V))
    (tailIn : ∀ x ∈ tailSample, square.mem x second)
    (windowEnd : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ succ tailLength)
    (lowerEnd : ((5*cutoff+6)+3).val ∈ succ tailLength)
    (upperEnd : (((5*cutoff+6)+1)+3).val ∈ succ tailLength)
    (markerFirst : square.mem marker first) (markerBelow : square.mem marker dividing) :
    let placement := OrdinalSample.enumerate order (succ tailLength) (insert marker tailSample)
    marker ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 2 (5*cutoff+6).val) ∧
    marker ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 1 (5*cutoff+6).val) := by
  let placement (point : V) := OrdinalSample.enumerate order (succ tailLength) (insert point tailSample)
  have firstOrdinal (point : V) (inside : square.mem point first) : IsOrdinal point :=
    square.ordinal_native readsMembership (prepared.2.1 point inside).1
  have tailFirst (point : V) (inside : point ∈ tailSample) : square.mem point first :=
    (prepared.2.2.2.2.2.1 point (tailIn point inside)).1
  have smaller (point : V) (pointBelow : square.mem point dividing) :
      ∀ object ∈ tailSample, point ∈ object := by
    intro object member
    have higher := (prepared.2.2.2.2.2.1 object (tailIn object member)).2
    exact (firstOrdinal object (tailFirst object member)).transitive dividing
      ((readsMembership dividing object).mp higher) point ((readsMembership point dividing).mp pointBelow)
  have prepends (point : V) (pointFirst : square.mem point first) (pointBelow : square.mem point dividing) :
      Prepends point tailPlacement (placement point) :=
    OrdinalSample.enumerate_prepends order tailEnumeration tailNatural
      (firstOrdinal point pointFirst) (smaller point pointBelow)
  have enumerates (point : V) (pointFirst : square.mem point first) (pointBelow : square.mem point dividing) :
      OrdinalSample.Enumerates (succ tailLength) (insert point tailSample) (placement point) :=
    tailEnumeration.prepend tailNatural (firstOrdinal point pointFirst) (smaller point pointBelow)
      (prepends point pointFirst pointBelow)
  have subsetFirst (point : V) (pointFirst : square.mem point first) :
      OpenTuring.SetTheory.Membership.Subset square.mem (insert point tailSample) first := by
    intro object member
    rcases mem_insert.mp ((readsMembership object _).mp member) with same | old
    · exact same ▸ pointFirst
    · exact tailFirst object old
  have sampleInside (point : V) (pointFirst : square.mem point first) : insert point tailSample ∈ ℘ (top : V) :=
    mem_power_iff.mpr fun object member => (readsMembership object _).mp
      (prepared.1 object (subsetFirst point pointFirst object ((readsMembership object _).mpr member)))
  have colorSame (x y : V) (xFirst : square.mem x first) (xBelow : square.mem x dividing)
      (yFirst : square.mem y first) (yBelow : square.mem y dividing) :
      firstColor ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
        (SupportedAlgebra.membership_defined ladder top) (placement x) cutoff.val (5*cutoff+6).val =
      firstColor ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
        (SupportedAlgebra.membership_defined ladder top) (placement y) cutoff.val (5*cutoff+6).val :=
    firstColors_of_homogeneous ladder top square readsMembership
      (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      (SupportedAlgebra.membership_defined ladder top) prepared.2.2.2.2.1
      (sampleInside x xFirst) (sampleInside y yFirst) (subsetFirst x xFirst) (subsetFirst y yFirst)
      (square.orderType_of_increasing_enumeration readsMembership (enumerates x xFirst xBelow))
      (square.orderType_of_increasing_enumeration readsMembership (enumerates y yFirst yBelow))
      (enumerates x xFirst xBelow) (enumerates y yFirst yBelow)
  have baseline := enumerates marker markerFirst markerBelow
  have baselinePrepend := prepends marker markerFirst markerBelow
  have tailFinite : lh tailPlacement ∈ (ω : V) := tailEnumeration.length_eq.symm ▸ tailNatural
  have available : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh (placement marker) :=
    baseline.length_eq.symm ▸ windowEnd
  have levelsBounded : ∀ level ∈ insert marker tailSample, level ∈ succ (top : V) :=
    fun level member => mem_succ_iff.mpr (.inr ((mem_power_iff.mp (sampleInside marker markerFirst)) level member))
  have levelsProper : ∀ level ∈ insert marker tailSample, level ≠ 0 := by
    intro level member zero
    have property := (prepared.2.1 level
      (subsetFirst marker markerFirst level ((readsMembership level _).mpr member))).2
    apply property
    apply (square.empty_unique level).mp
    intro object contains
    exact not_mem_empty (by simpa only [zero,zero_def] using (readsMembership object level).mp contains)
  have lowerValid : Tower.FourLevelFrame.Valid ladder top
      (frameContext (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 1 (5*cutoff+6).val)) := by
    simpa only [NaturalOffsets.shift_one] using supported_frame_valid ladder top baseline
      (ω_succ_closed tailNatural) levelsBounded levelsProper code (5*cutoff+6) lowerEnd
  have upperValid : Tower.FourLevelFrame.Valid ladder top
      (frameContext (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 2 (5*cutoff+6).val)) := by
    simpa only [shift_two,add_assoc,one_add_one_eq_two] using supported_frame_valid ladder top baseline
      (ω_succ_closed tailNatural) levelsBounded levelsProper code ((5*cutoff+6)+1) upperEnd
  have lowerConstant : ∀ x y, square.mem x first → square.mem x dividing →
      square.mem y first → square.mem y dividing →
      (x ∈ badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 1 (5*cutoff+6).val) ↔
       y ∈ badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 1 (5*cutoff+6).val)) := by
    intro x y xFirst xBelow yFirst yBelow
    exact (firstColor_lower_constancy ladder top (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      baselinePrepend (prepends x xFirst xBelow) tailFinite below available
      (colorSame marker x markerFirst markerBelow xFirst xBelow)).symm.trans
        (firstColor_lower_constancy ladder top (SupportedAlgebra.algebra ladder top)
          (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
          baselinePrepend (prepends y yFirst yBelow) tailFinite below available
          (colorSame marker y markerFirst markerBelow yFirst yBelow))
  have upperConstant : ∀ x y, square.mem x first → square.mem x dividing →
      square.mem y first → square.mem y dividing →
      (x ∈ badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 2 (5*cutoff+6).val) ↔
       y ∈ badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
        (NaturalOffsets.shift 2 (5*cutoff+6).val)) := by
    intro x y xFirst xBelow yFirst yBelow
    exact (firstColor_upper_constancy ladder top (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      baselinePrepend (prepends x xFirst xBelow) tailFinite below available
      (colorSame marker x markerFirst markerBelow xFirst xBelow)).symm.trans
        (firstColor_upper_constancy ladder top (SupportedAlgebra.algebra ladder top)
          (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
          baselinePrepend (prepends y yFirst yBelow) tailFinite below available
          (colorSame marker y markerFirst markerBelow yFirst yBelow))
  exact ⟨prepared.marker_membership_false square readsMembership
    (badPaths_finite ladder top (SupportedAlgebra.algebra ladder top) upperValid) upperConstant marker markerFirst markerBelow,
    prepared.marker_membership_false square readsMembership
    (badPaths_finite ladder top (SupportedAlgebra.algebra ladder top) lowerValid) lowerConstant marker markerFirst markerBelow⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
