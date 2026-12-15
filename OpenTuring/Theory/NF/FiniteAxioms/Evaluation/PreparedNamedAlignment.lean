module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedNamedIndices
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedPrefixPlacement
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedPrefixBounds
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousPrefixTruth
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PrefixMemberLocality
import Mathlib.Tactic.Ring

/-! Actual bounded named-index alignment from two-stage preparation.
The auxiliary prefix placement, its low injection, the propagated
canonical-domain bound, and both homogeneous comparison samples are
constructed. No support, cardinality, admission, or common-truth premise
is required of the caller beyond the actual preparation witness. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open MarkerColors
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prepared_named_indices_agree {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A} {first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point) (cutoff : N)
    (admissionReading : ∀ level entry : Point, square.square.rel admitted level.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff.val level)
    (prepared : square.PreparationWitness host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (SupportedAlgebra.firstGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      (SupportedAlgebra.secondGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      first second dividing)
    {fullSample full : Point}
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full)
    (inSecond : OpenTuring.SetTheory.Membership.Subset square.mem fullSample.val second) :
    NamedIndicesAgree ladder top (mainPlacement full cutoff) (2*(5*cutoff+6)) cutoff := by
  have inFirst : OpenTuring.SetTheory.Membership.Subset square.mem fullSample.val first :=
    fun point contains => (prepared.2.2.2.2.2.1 point (inSecond point contains)).1
  have below : fullSample ⊆ (top : Point) := fun point contains =>
    (readsMembership point.val (top : Point).val).mp
      (prepared.1 point.val (inFirst point.val ((readsMembership point.val fullSample.val).mpr contains)))
  have proper : ∀ point ∈ fullSample, point ≠ 0 := by
    intro point contains zero
    have nonzero := (prepared.2.1 point.val
      (inFirst point.val ((readsMembership point.val fullSample.val).mpr contains))).2
    apply nonzero
    apply (square.empty_unique point.val).mp
    intro member memberIn
    have emptyPoint : point.val = (∅ : V) := by rw [zero]; exact TransitiveClass.empty_val
    exact not_mem_empty (emptyPoint ▸ (readsMembership member point.val).mp memberIn)
  let radius : N := 5*cutoff+6
  let truth : N → Prop := fun atom => atom.val ∈ InternalAtoms.truthSet (SupportedAlgebra.algebra ladder top)
    (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
    (mainPlacement full cutoff) cutoff.val radius.val
  have mainEnumeration := mainPlacement_enumerates cutoff enumeration
  have mainSub := mainPlacement_subset cutoff enumeration
  have mainInSecond : OpenTuring.SetTheory.Membership.Subset square.mem (range (mainPlacement full cutoff)).val second := by
    intro point contains
    have native := (readsMembership point _).mp contains
    let object : Point := ⟨point,TransitiveClass.mem (range (mainPlacement full cutoff)).property native⟩
    exact inSecond point ((readsMembership point fullSample.val).mpr (mainSub object native))
  have mainBelow : range (mainPlacement full cutoff) ⊆ (top : Point) :=
    fun point contains => below point (mainSub point contains)
  have space : (5 : N) ≤ 2*radius := by
    rw [show 2*radius = 10*cutoff+12 by dsimp [radius]; ring]
    exact (show (5 : N) ≤ 12 by norm_num).trans (by simp)
  have endpoint : 2*radius+8 < 3*radius+6 := by
    rw [show 2*radius+8 = 10*cutoff+20 by dsimp [radius]; ring,
      show 3*radius+6 = 15*cutoff+24 by dsimp [radius]; ring]
    exact SampleBounds.affine_lt cutoff (by decide) (by decide)
  have mainWindow : Window top (mainPlacement full cutoff) (2*radius) :=
    window_of_enumeration mainEnumeration space endpoint
      (fun point contains => mem_succ_iff.mpr (.inr (mainBelow point contains)))
      (fun point contains => proper point (mainSub point contains))
  have mainCommon : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      (mainPlacement full cutoff) cutoff radius (2*radius+5) truth :=
    main_window_truth ladder top square readsMembership (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      cutoff prepared.2.2.2.2.1 enumeration inFirst below
  obtain ⟨prefixSample,extended,prefixEnumeration,prefixFirst,prefixBelow,_,atDividing,tailRead,_⟩ :=
    prepared_prefix_placement ladder top square readsMembership allOrdinals hostReading cutoff prepared enumeration inSecond
  have prefixCommon : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      extended cutoff radius (4*radius+10) truth :=
    prefix_window_truth ladder top square readsMembership (SupportedAlgebra.algebra ladder top)
      (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
      cutoff prepared.2.2.2.2.1 enumeration prefixEnumeration inFirst prefixFirst below prefixBelow
  let dividingPoint : Point := ⟨dividing,allOrdinals dividing
    (square.ordinal_native readsMembership (prepared.2.1 dividing prepared.2.2.1).1)⟩
  have dividingRead : znth extended (2*radius+4).val = dividingPoint := Subtype.ext atDividing
  intro graph object _ objectBound flagBounds flags term termBound upperMember _
  have domainBound := prepared_prefix_domain_bound ladder top square readsMembership allOrdinals hasOmega
    hostReading cutoff graph object objectBound prepared mainWindow mainCommon prefixEnumeration prefixFirst
    prefixCommon flagBounds flags
  rw [prefix_members_eq_main ladder top cutoff object enumeration prefixEnumeration.length_eq tailRead objectBound.le,
    dividingRead] at domainBound
  have admittedIndex : CanonicalEnumeration.index order
      (membersAt ladder top (mainPlacement full cutoff) (2*radius) object 1)
      (evalAt ladder top (mainPlacement full cutoff) (2*radius) term 1) ∈ CanonicalAdmission.indexBound ladder dividingPoint :=
    domainBound _ (CanonicalEnumeration.index_mem order upperMember)
  exact (main_named_indices_of_admission ladder top square readsMembership cutoff term object
    (admissionReading dividingPoint) prepared.2.2.2.2.2.2.2 mainEnumeration mainInSecond mainBelow
    termBound objectBound upperMember admittedIndex).2

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
