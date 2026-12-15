module
public import OpenTuring.SetTheory.Classes.TransitiveClassHostedSamples
public import OpenTuring.SetTheory.Order.OrdinalSampleConcat
public import OpenTuring.SetTheory.Order.OrdinalSamplePrepend
public import OpenTuring.SetTheory.Omega.Peano

/-! Extend an actual hosted increasing sample by a hosted initial block
and the preparation's dividing ordinal. The construction is uniform in
both internal lengths and preserves the literal entries of the supplied
sample. Neither homogeneous set is assumed to belong to the inner class. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order
open OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem val_add val_add_one)
open scoped FFL.FirstOrder.Arithmetic

variable {A : Type u} {V : Type} {M : Algebra A} (square : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation

theorem PreparationWitness.prefix_inner_enumeration
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x)
    {host admitted : A} {length palette delta firstGraph table first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point)
    (prepared : square.PreparationWitness host admitted (ω : V) length palette delta firstGraph table first second dividing)
    {rightLength : N} {rightSample right : Point}
    (rightEnumeration : OrdinalSample.Enumerates rightLength.val rightSample right)
    (rightIn : OpenTuring.SetTheory.Membership.Subset square.mem rightSample.val second)
    (prefixLength : N) :
    ∃ sample sequence : Point,
      OrdinalSample.Enumerates (prefixLength+1+rightLength).val sample sequence ∧
      OpenTuring.SetTheory.Membership.Subset square.mem sample.val first ∧
      (∀ point ∈ sample, square.mem point.val delta) ∧
      (∀ point ∈ sample, point ≠ 0) ∧
      (znth sequence prefixLength.val).val = dividing ∧
      (∀ index : N, index < rightLength →
        znth sequence (prefixLength+1+index).val = znth right index.val) ∧
      (∀ index : N, index < prefixLength → square.mem (znth sequence index.val).val dividing) := by
  have dividingOrdinal : IsOrdinal dividing :=
    square.ordinal_native readsMembership (prepared.2.1 dividing prepared.2.2.1).1
  let innerDividing : Point := ⟨dividing,allOrdinals dividing dividingOrdinal⟩
  have firstOrdinal (point : V) (inside : square.mem point first) : IsOrdinal point :=
    square.ordinal_native readsMembership (prepared.2.1 point inside).1
  obtain ⟨prefixSample,prefixSequence,prefixEnumeration,prefixIn⟩ :=
    prepared.2.2.2.1.increasing_inner square readsMembership hostReading
      (fun point inside => firstOrdinal point ((square.mem_inter first dividing point).mp inside).1)
      prefixLength.val (model_mem_omega prefixLength)
  have prefixFirst (point : Point) (inside : point ∈ prefixSample) : square.mem point.val first :=
    ((square.mem_inter first dividing point.val).mp
      (prefixIn point.val ((readsMembership point.val prefixSample.val).mpr inside))).1
  have prefixBelow (point : Point) (inside : point ∈ prefixSample) : point ∈ innerDividing :=
    (readsMembership point.val dividing).mp
      ((square.mem_inter first dividing point.val).mp
        (prefixIn point.val ((readsMembership point.val prefixSample.val).mpr inside))).2
  have rightFirst (point : Point) (inside : point ∈ rightSample) : square.mem point.val first :=
    (prepared.2.2.2.2.2.1 point.val (rightIn point.val ((readsMembership point.val rightSample.val).mpr inside))).1
  have rightAbove (point : Point) (inside : point ∈ rightSample) : innerDividing ∈ point :=
    (readsMembership dividing point.val).mp
      (prepared.2.2.2.2.2.1 point.val (rightIn point.val ((readsMembership point.val rightSample.val).mpr inside))).2
  have innerOrdinal : IsOrdinal innerDividing := (TransitiveClass.ordinal_iff innerDividing).mpr dividingOrdinal
  obtain ⟨tail,prepended⟩ := prepends_exists innerDividing right
    (rightEnumeration.length_eq.symm ▸ model_mem_omega rightLength)
  have tailEnumeration := rightEnumeration.prepend (model_mem_omega rightLength) innerOrdinal rightAbove prepended
  have separated : ∀ x ∈ prefixSample, ∀ y ∈ insert innerDividing rightSample, x ∈ y := by
    intro x xIn y yIn
    rcases mem_insert.mp yIn with same | old
    · exact same.symm ▸ prefixBelow x xIn
    · exact (rightEnumeration.ordinals y old).toIsTransitive.mem_trans (prefixBelow x xIn) (rightAbove y old)
  obtain ⟨sequence,joined⟩ := appendedSetPrefix_exists prefixEnumeration.seq
    (prefixEnumeration.length_eq.symm ▸ model_mem_omega prefixLength) tail (lh tail)
    (tailEnumeration.length_eq.symm ▸ ω_succ_closed (model_mem_omega rightLength))
  have enumeration := prefixEnumeration.concat tailEnumeration (model_mem_omega prefixLength)
    (ω_succ_closed (model_mem_omega rightLength)) separated joined
  let sample := prefixSample ∪ insert innerDividing rightSample
  have inFirst (point : Point) (inside : point ∈ sample) : square.mem point.val first := by
    rcases mem_union_iff.mp inside with left | remaining
    · exact prefixFirst point left
    · rcases mem_insert.mp remaining with same | right
      · exact same.symm ▸ prepared.2.2.1
      · exact rightFirst point right
  have size : OpenTuring.OmegaInterpretation.add prefixLength.val (SetTheory.succ rightLength.val) =
      (prefixLength+1+rightLength).val := by
    rw [←val_add_one,←val_add]
    congr 1
    rw [_root_.add_assoc,_root_.add_comm (1 : N) rightLength]
  refine ⟨sample,sequence,size ▸ enumeration,?_,?_,?_,?_,?_,?_⟩
  · intro point inside
    have native := (readsMembership point sample.val).mp inside
    exact inFirst ⟨point,TransitiveClass.mem sample.property native⟩ native
  · intro point inside
    exact prepared.1 point.val (inFirst point inside)
  · intro point inside zero
    apply (prepared.2.1 point.val (inFirst point inside)).2
    apply (square.empty_unique point.val).mp
    intro object contains
    have emptyPoint : point.val = (∅ : V) := by rw [zero]; exact TransitiveClass.empty_val
    exact not_mem_empty (emptyPoint ▸ (readsMembership object point.val).mp contains)
  · have zeroIn : (0 : Point) ∈ lh tail :=
      tailEnumeration.length_eq.symm ▸ (cases_mem_succ_nat (model_mem_omega rightLength)).1
    have head := joined.last 0 zeroIn
    rw [prefixEnumeration.length_eq,OpenTuring.OmegaInterpretation.add_zero,prepended.head] at head
    exact congrArg Subtype.val head
  · intro index indexIn
    have nextIn : SetTheory.succ index.val ∈ lh tail :=
      tailEnumeration.length_eq.symm ▸ OpenTuring.OmegaInterpretation.omega_succ_lt_succ index.val rightLength.val
        (model_mem_omega index) (model_mem_omega rightLength) ((lt_iff_mem _ _).mp indexIn)
    have read := joined.last (SetTheory.succ index.val) nextIn
    rw [prefixEnumeration.length_eq,prepended.tail index.val (rightEnumeration.length_eq.symm ▸ (lt_iff_mem _ _).mp indexIn)] at read
    have shifted : OpenTuring.OmegaInterpretation.add prefixLength.val (SetTheory.succ index.val) =
        (prefixLength+1+index).val := by
      rw [←val_add_one,←val_add]
      congr 1
      rw [_root_.add_assoc,_root_.add_comm (1 : N) index]
    exact shifted ▸ read
  · intro index indexIn
    rw [joined.first index.val (prefixEnumeration.length_eq.symm ▸ (lt_iff_mem _ _).mp indexIn)]
    exact (readsMembership _ _).mpr (prefixBelow _ (prefixEnumeration.value_mem ((lt_iff_mem _ _).mp indexIn)))

end OpenTuring.SquareRepresentation.SquareContext
