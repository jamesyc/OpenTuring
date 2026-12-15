module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedMarkerExclusionInClass
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SampleBounds
public import OpenTuring.SetTheory.Classes.TransitiveClassHostedSamples

/-! Every actual sample in the first homogeneous set has false upper
and lower marker bits. A witness with a first marker below the dividing
ordinal is constructed from preparation, and its proved false bits are
transferred through the actual first-colour equality. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prepared_sample_markers_absent {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A} {table first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point)
    (cutoff code : N) (below : code < cutoff)
    (prepared : square.PreparationWitness host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (firstSampleColorGraph ladder top (SupportedAlgebra.algebra ladder top)
        (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
        (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      table first second dividing)
    {sample placement : Point}
    (enumeration : OrdinalSample.Enumerates (10*cutoff+15).val sample placement)
    (inFirst : OpenTuring.SetTheory.Membership.Subset square.mem sample.val first) :
    znth placement 0 ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 2 (5*cutoff+6).val) ∧
    znth placement 0 ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (NaturalOffsets.shift 1 (5*cutoff+6).val) := by
  have firstOrdinal (point : V) (inside : square.mem point first) : IsOrdinal point :=
    square.ordinal_native readsMembership (prepared.2.1 point inside).1
  have secondOrdinals (point : V) (inside : square.mem point second) : IsOrdinal point :=
    firstOrdinal point (prepared.2.2.2.2.2.1 point inside).1
  obtain ⟨tailSample,tail,tailEnumeration,tailSubset⟩ :=
    prepared.2.2.2.2.2.2.1.increasing_inner square readsMembership hostReading secondOrdinals
      (10*cutoff+14).val (model_mem_omega _)
  obtain ⟨marker,markerFirst,markerBelow,_⟩ :=
    prepared.marker_exists_outside_finite square readsMembership InternallyFinite.empty
  let markerPoint : Point := ⟨marker,allOrdinals marker (firstOrdinal marker markerFirst)⟩
  have tailIn (point : Point) (inside : point ∈ tailSample) : square.mem point.val second :=
    tailSubset point.val ((readsMembership point.val tailSample.val).mpr inside)
  have tailFirst (point : Point) (inside : point ∈ tailSample) : square.mem point.val first :=
    (prepared.2.2.2.2.2.1 point.val (tailIn point inside)).1
  have markerOrdinal : IsOrdinal markerPoint := (TransitiveClass.ordinal_iff markerPoint).mpr
    (firstOrdinal marker markerFirst)
  have smaller (point : Point) (inside : point ∈ tailSample) : markerPoint ∈ point :=
    (firstOrdinal point.val (tailFirst point inside)).transitive dividing
      ((readsMembership dividing point.val).mp (prepared.2.2.2.2.2.1 point.val (tailIn point inside)).2)
      marker ((readsMembership marker dividing).mp markerBelow)
  let baseline := OrdinalSample.enumerate order (succ (10*cutoff+14).val) (insert markerPoint tailSample)
  have prepends := OrdinalSample.enumerate_prepends order tailEnumeration (model_mem_omega _)
    markerOrdinal smaller
  have baselineEnumeration := tailEnumeration.prepend (model_mem_omega _) markerOrdinal smaller prepends
  have baselineFirst : OpenTuring.SetTheory.Membership.Subset square.mem (insert markerPoint tailSample : Point).val first := by
    intro point contains
    have native := (readsMembership point _).mp contains
    rw [TransitiveClass.insert_val] at native
    rcases mem_insert.mp native with same | old
    · exact same ▸ markerFirst
    · exact tailFirst ⟨point,TransitiveClass.mem tailSample.property old⟩ old
  have sampleInside : sample ∈ ℘ (top : Point) := mem_power_iff.mpr fun point contains =>
    (readsMembership point.val _).mp (prepared.1 point.val
      (inFirst point.val ((readsMembership point.val sample.val).mpr contains)))
  have baselineInside : insert markerPoint tailSample ∈ ℘ (top : Point) := mem_power_iff.mpr fun point contains =>
    (readsMembership point.val _).mp (prepared.1 point.val
      (baselineFirst point.val ((readsMembership point.val _).mpr contains)))
  have baselineEnumeration' : OrdinalSample.Enumerates (10*cutoff+15).val (insert markerPoint tailSample) baseline := by
    simpa only [baseline,SampleBounds.tail_successor] using baselineEnumeration
  have colors := firstColors_of_ambient_homogeneous ladder top square readsMembership
    (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
    (SupportedAlgebra.membership_defined ladder top) prepared.2.2.2.2.1
    sampleInside baselineInside inFirst baselineFirst enumeration baselineEnumeration'
  have absent := prepared_marker_paths_absent_in_class ladder top square readsMembership allOrdinals hasOmega
    (marker := markerPoint) cutoff code below
    (by simpa only [SampleBounds.tail_successor] using prepared)
    tailEnumeration (model_mem_omega _) tailIn (SampleBounds.window_end cutoff)
    (SampleBounds.lower_end cutoff) (SampleBounds.upper_end cutoff) markerFirst markerBelow
  have upper := markerSet_bit_iff ladder top (SupportedAlgebra.algebra ladder top)
    (firstColor_upper ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      (SupportedAlgebra.membership_defined ladder top) colors) ((lt_iff_mem code cutoff).mp below)
  have lower := markerSet_bit_iff ladder top (SupportedAlgebra.algebra ladder top)
    (firstColor_lower ladder top (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      (SupportedAlgebra.membership_defined ladder top) colors) ((lt_iff_mem code cutoff).mp below)
  have head : znth baseline 0 = markerPoint := prepends.head
  rw [head] at upper lower
  exact ⟨fun contains => absent.1 (upper.mp contains),fun contains => absent.2 (lower.mp contains)⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
