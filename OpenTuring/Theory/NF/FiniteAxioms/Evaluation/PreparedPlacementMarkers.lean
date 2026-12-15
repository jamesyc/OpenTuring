module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedSampleMarkers
public import OpenTuring.SetTheory.Recursion.NaturalSequenceSlices
import Mathlib.Tactic.Ring

/-! Transfer the proved false marker bits to an actual long placement.
The displayed marker is the first point of a constructed consecutive
sample, and equality of its selected bad-path sets is proved by literal
locality at both evaluated-set positions. -/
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

theorem prepared_slice_markers_absent {A : Type u} {M : Algebra A} (square : SquareContext M V)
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
    {sample placement : Point} (length start : N)
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (inFirst : OpenTuring.SetTheory.Membership.Subset square.mem sample.val first)
    (fits : start+(2*(5*cutoff+6)+3) ≤ length) :
    znth placement start.val ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (start+(5*cutoff+6)+2).val ∧
    znth placement start.val ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (start+(5*cutoff+6)+1).val := by
  let radius : N := 5*cutoff+6
  let selected := NaturalSequence.slice placement start.val (2*radius+3).val
  have selectedEnumeration := NaturalSequence.slice_enumerates enumeration start (2*radius+3) fits
  have selectedRange : range selected ⊆ sample := NaturalSequence.slice_range_subset enumeration start (2*radius+3) fits
  have selectedFirst : OpenTuring.SetTheory.Membership.Subset square.mem (range selected).val first := by
    intro point contains
    have native := (readsMembership point _).mp contains
    let object : Point := ⟨point,TransitiveClass.mem (range selected).property native⟩
    exact inFirst point ((readsMembership point sample.val).mpr (selectedRange object native))
  have selectedEnumeration' : OrdinalSample.Enumerates (10*cutoff+15).val (range selected) selected := by
    have lengthEq : (2*radius+3).val = (10*cutoff+15).val :=
      congrArg OpenTuring.FirstOrder.DirectTranslation.Model.val (SampleBounds.sampleLength_eq cutoff)
    rw [←lengthEq]
    exact selectedEnumeration
  have absent := prepared_sample_markers_absent ladder top square readsMembership allOrdinals hasOmega
    hostReading cutoff code below prepared selectedEnumeration' selectedFirst
  have zeroInside : (0 : N) < 2*radius+3 := by
    exact (show (0 : N) < 3 by norm_num).trans_le (by simp)
  have firstRead : znth selected 0 = znth placement start.val := by
    simpa only [selected,OpenTuring.OmegaInterpretation.val_zero,add_zero] using
      NaturalSequence.slice_natural_nth placement start (2*radius+3) 0 zeroInside
  have termRadius : 5*code+5 ≤ radius := InternalAtoms.term_radius_le below.le
  have upperEnd : (radius+2)+(5*code+5) < 2*radius+3 := by
    have bounded := NaturalWindows.add_on_left termRadius (radius+2)
    rw [show (radius+2)+radius = 2*radius+2 by ring] at bounded
    apply bounded.trans_lt
    simpa only [Nat.cast_ofNat] using SampleBounds.affine_lt radius (first := 2) (second := 2)
      (left := 2) (right := 3) (by decide) (by decide)
  have lowerEnd : (radius+1)+(5*code+5) < 2*radius+3 := by
    have bounded := NaturalWindows.add_on_left termRadius (radius+1)
    rw [show (radius+1)+radius = 2*radius+1 by ring] at bounded
    apply bounded.trans_lt
    simpa only [Nat.cast_ofNat,Nat.cast_one] using SampleBounds.affine_lt radius (first := 2) (second := 2)
      (left := 1) (right := 3) (by decide) (by decide)
  have upperLocal : badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val (start+radius+2).val =
      badPaths ladder top (SupportedAlgebra.algebra ladder top) selected code.val (radius+2).val := by
    simpa only [add_assoc] using badPaths_local ladder top (SupportedAlgebra.algebra ladder top)
      (NaturalSequence.slice_agrees placement length start (2*radius+3) (5*code+5) (radius+2)
        enumeration.length_eq fits (termRadius.trans (by simp)) upperEnd)
  have lowerLocal : badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val (start+radius+1).val =
      badPaths ladder top (SupportedAlgebra.algebra ladder top) selected code.val (radius+1).val := by
    simpa only [add_assoc] using badPaths_local ladder top (SupportedAlgebra.algebra ladder top)
      (NaturalSequence.slice_agrees placement length start (2*radius+3) (5*code+5) (radius+1)
        enumeration.length_eq fits (termRadius.trans (by simp)) lowerEnd)
  rw [upperLocal,lowerLocal]
  simpa only [shift_two,NaturalOffsets.shift_one,firstRead] using absent

theorem prepared_main_markers_absent {A : Type u} {M : Algebra A} (square : SquareContext M V)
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
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+6).val sample placement)
    (inFirst : OpenTuring.SetTheory.Membership.Subset square.mem sample.val first) :
    znth placement (5*cutoff+6).val ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (2*(5*cutoff+6)+2).val ∧
    znth placement (5*cutoff+6).val ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top) placement code.val
      (2*(5*cutoff+6)+1).val := by
  have fits : (5*cutoff+6)+(2*(5*cutoff+6)+3) ≤ 3*(5*cutoff+6)+6 := by
    rw [show (5*cutoff+6)+(2*(5*cutoff+6)+3) = 3*(5*cutoff+6)+3 by ring]
    exact (SampleBounds.affine_lt (5*cutoff+6) (by decide) (by decide)).le
  have absent := prepared_slice_markers_absent ladder top square readsMembership allOrdinals hasOmega hostReading
    cutoff code below prepared (3*(5*cutoff+6)+6) (5*cutoff+6) enumeration inFirst fits
  simpa only [show (5*cutoff+6)+(5*cutoff+6) = 2*(5*cutoff+6) by ring] using absent

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
