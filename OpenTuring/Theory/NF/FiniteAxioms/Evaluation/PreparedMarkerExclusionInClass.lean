module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstSampleColorsInClass
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedMarkerExclusion
public import OpenTuring.SetTheory.Classes.TransitiveClassFinite

/-! The first-marker exclusion argument across the actual ambient/inner
model boundary. Colours, evaluations, frames and finite bad-path sets
belong to the transitive inner model; preparation and its two homogeneous
sets are ambient. Absolute omega transfers the finite obstruction bound. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prepared_marker_paths_absent_in_class {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A} {table first second dividing : V}
    {tailLength tailSample tailPlacement marker : Point}
    (cutoff code : N) (below : code < cutoff)
    (prepared : square.PreparationWitness host admitted (ω : V) (succ tailLength : Point).val
      (firstPalette cutoff.val).val (top : Point).val
      (firstSampleColorGraph ladder top (SupportedAlgebra.algebra ladder top)
        (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
        (℘ (top : Point)) (succ tailLength) cutoff.val (5*cutoff+6).val).val table first second dividing)
    (tailEnumeration : OrdinalSample.Enumerates tailLength tailSample tailPlacement)
    (tailNatural : tailLength ∈ (ω : Point))
    (tailIn : ∀ x : Point, x ∈ tailSample → square.mem x.val second)
    (windowEnd : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ succ tailLength)
    (lowerEnd : ((5*cutoff+6)+3).val ∈ succ tailLength)
    (upperEnd : (((5*cutoff+6)+1)+3).val ∈ succ tailLength)
    (markerFirst : square.mem marker.val first) (markerBelow : square.mem marker.val dividing) :
    let placement := OrdinalSample.enumerate order (succ tailLength) (insert marker tailSample)
    marker ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 2 (5*cutoff+6).val) ∧
    marker ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 1 (5*cutoff+6).val) := by
  let placement (point : Point) := OrdinalSample.enumerate order (succ tailLength) (insert point tailSample)
  have firstOrdinal (point : Point) (inside : square.mem point.val first) : IsOrdinal point :=
    (TransitiveClass.ordinal_iff point).mpr (square.ordinal_native readsMembership (prepared.2.1 point.val inside).1)
  have tailFirst (point : Point) (inside : point ∈ tailSample) : square.mem point.val first :=
    (prepared.2.2.2.2.2.1 point.val (tailIn point inside)).1
  have smaller (point : Point) (pointBelow : square.mem point.val dividing) :
      ∀ object ∈ tailSample, point ∈ object := by
    intro object member
    have higher := (prepared.2.2.2.2.2.1 object.val (tailIn object member)).2
    exact ((TransitiveClass.ordinal_iff object).mp (firstOrdinal object (tailFirst object member))).transitive
      dividing ((readsMembership dividing object.val).mp higher) point.val
      ((readsMembership point.val dividing).mp pointBelow)
  have prepends (point : Point) (pointFirst : square.mem point.val first) (pointBelow : square.mem point.val dividing) :
      Prepends point tailPlacement (placement point) :=
    OrdinalSample.enumerate_prepends order tailEnumeration tailNatural
      (firstOrdinal point pointFirst) (smaller point pointBelow)
  have enumerates (point : Point) (pointFirst : square.mem point.val first) (pointBelow : square.mem point.val dividing) :
      OrdinalSample.Enumerates (succ tailLength) (insert point tailSample) (placement point) :=
    tailEnumeration.prepend tailNatural (firstOrdinal point pointFirst) (smaller point pointBelow)
      (prepends point pointFirst pointBelow)
  have subsetFirst (point : Point) (pointFirst : square.mem point.val first) :
      OpenTuring.SetTheory.Membership.Subset square.mem (insert point tailSample : Point).val first := by
    intro object member
    have native := (readsMembership object _).mp member
    rw [TransitiveClass.insert_val] at native
    rcases mem_insert.mp native with same | old
    · exact same ▸ pointFirst
    · exact tailFirst ⟨object,TransitiveClass.mem tailSample.property old⟩ old
  have sampleInside (point : Point) (pointFirst : square.mem point.val first) :
      insert point tailSample ∈ ℘ (top : Point) :=
    mem_power_iff.mpr fun object member => (readsMembership object.val _).mp
      (prepared.1 object.val (subsetFirst point pointFirst object.val ((readsMembership object.val _).mpr member)))
  have colorSame (x y : Point) (xFirst : square.mem x.val first) (xBelow : square.mem x.val dividing)
      (yFirst : square.mem y.val first) (yBelow : square.mem y.val dividing) :
      firstColor ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
        (SupportedAlgebra.membership_defined ladder top) (placement x) cutoff.val (5*cutoff+6).val =
      firstColor ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
        (SupportedAlgebra.membership_defined ladder top) (placement y) cutoff.val (5*cutoff+6).val :=
    firstColors_of_ambient_homogeneous ladder top square readsMembership
      (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      (SupportedAlgebra.membership_defined ladder top) prepared.2.2.2.2.1
      (sampleInside x xFirst) (sampleInside y yFirst) (subsetFirst x xFirst) (subsetFirst y yFirst)
      (enumerates x xFirst xBelow) (enumerates y yFirst yBelow)
  have baseline := enumerates marker markerFirst markerBelow
  have baselinePrepend := prepends marker markerFirst markerBelow
  have tailFinite : lh tailPlacement ∈ (ω : Point) := tailEnumeration.length_eq.symm ▸ tailNatural
  have available : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh (placement marker) :=
    baseline.length_eq.symm ▸ windowEnd
  have levelsBounded : ∀ level ∈ insert marker tailSample, level ∈ succ (top : Point) :=
    fun level member => mem_succ_iff.mpr (.inr ((mem_power_iff.mp (sampleInside marker markerFirst)) level member))
  have levelsProper : ∀ level ∈ insert marker tailSample, level ≠ 0 := by
    intro level member zero
    have property := (prepared.2.1 level.val
      (subsetFirst marker markerFirst level.val ((readsMembership level.val _).mpr member))).2
    apply property
    apply (square.empty_unique level.val).mp
    intro object contains
    have emptyLevel : level.val = (∅ : V) := by rw [zero]; exact TransitiveClass.empty_val
    exact not_mem_empty (emptyLevel ▸ (readsMembership object level.val).mp contains)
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
  let lowerBad := badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
    (NaturalOffsets.shift 1 (5*cutoff+6).val)
  let upperBad := badPaths ladder top (SupportedAlgebra.algebra ladder top) (placement marker) code.val
    (NaturalOffsets.shift 2 (5*cutoff+6).val)
  have lowerRead (x : V) (xFirst : square.mem x first) (xBelow : square.mem x dividing) :
      marker.val ∈ lowerBad.val ↔ x ∈ lowerBad.val := by
    let point : Point := ⟨x,allOrdinals x (square.ordinal_native readsMembership (prepared.2.1 x xFirst).1)⟩
    exact firstColor_lower_constancy ladder top (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      baselinePrepend (prepends point xFirst xBelow) tailFinite below available
      (colorSame marker point markerFirst markerBelow xFirst xBelow)
  have upperRead (x : V) (xFirst : square.mem x first) (xBelow : square.mem x dividing) :
      marker.val ∈ upperBad.val ↔ x ∈ upperBad.val := by
    let point : Point := ⟨x,allOrdinals x (square.ordinal_native readsMembership (prepared.2.1 x xFirst).1)⟩
    exact firstColor_upper_constancy ladder top (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      baselinePrepend (prepends point xFirst xBelow) tailFinite below available
      (colorSame marker point markerFirst markerBelow xFirst xBelow)
  have lowerFinite := TransitiveClass.internallyFinite_val hasOmega
    (badPaths_finite ladder top (SupportedAlgebra.algebra ladder top) lowerValid)
  have upperFinite := TransitiveClass.internallyFinite_val hasOmega
    (badPaths_finite ladder top (SupportedAlgebra.algebra ladder top) upperValid)
  exact ⟨prepared.marker_membership_false square readsMembership upperFinite
    (fun x y xFirst xBelow yFirst yBelow => (upperRead x xFirst xBelow).symm.trans (upperRead y yFirst yBelow))
    marker.val markerFirst markerBelow,
    prepared.marker_membership_false square readsMembership lowerFinite
    (fun x y xFirst xBelow yFirst yBelow => (lowerRead x xFirst xBelow).symm.trans (lowerRead y yFirst yBelow))
    marker.val markerFirst markerBelow⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
