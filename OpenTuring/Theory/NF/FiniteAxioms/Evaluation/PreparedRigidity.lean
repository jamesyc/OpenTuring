module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedMainTruth
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedPlacementMarkers
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MainRigidity

/-! The actual two-stage preparation produces a main evaluated placement
whose bounded positive flags have a finite pointwise mixed-graph support.
The support, common truth, marker exclusion, and every internal descent
are constructed from the preparation witness. -/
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

theorem prepared_main_support {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A} {table first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point) (cutoff : N)
    (prepared : square.PreparationWitness host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (SupportedAlgebra.firstGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      table first second dividing) :
    ∃ sample full : Point,
      OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val sample full ∧
      OpenTuring.SetTheory.Membership.Subset square.mem sample.val second ∧
      sample ⊆ (top : Point) ∧ (∀ point ∈ sample, point ≠ 0) ∧
      SupportedWindow.Window top (mainPlacement full cutoff) (2*(5*cutoff+6)) ∧
      WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
        (mainPlacement full cutoff) cutoff (5*cutoff+6) (2*(5*cutoff+6)+5)
        (fun atom => atom.val ∈ InternalAtoms.truthSet (SupportedAlgebra.algebra ladder top)
          (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
          (mainPlacement full cutoff) cutoff.val (5*cutoff+6).val) ∧
      SupportedWindow.BoundedFlagsHaveSupport ladder top (mainPlacement full cutoff) (2*(5*cutoff+6)) cutoff := by
  obtain ⟨sample,full,enumeration,inSecond,below,proper,window,common⟩ :=
    prepared_main_truth ladder top square readsMembership hostReading cutoff prepared
  have mainEnumeration := mainPlacement_enumerates cutoff enumeration
  have mainSub := mainPlacement_subset cutoff enumeration
  have inFirst : OpenTuring.SetTheory.Membership.Subset square.mem (range (mainPlacement full cutoff)).val first := by
    intro point contains
    have native := (readsMembership point _).mp contains
    let object : Point := ⟨point,TransitiveClass.mem (range (mainPlacement full cutoff)).property native⟩
    exact (prepared.2.2.2.2.2.1 point (inSecond point
      ((readsMembership point sample.val).mpr (mainSub object native)))).1
  have supported := SupportedWindow.main_bounded_flags_have_support ladder top mainEnumeration
    (SampleBounds.radius_ge_six cutoff)
    (fun point inside => mem_succ_iff.mpr (.inr (below point (mainSub point inside))))
    (fun point inside => proper point (mainSub point inside)) window common
    (fun object objectBound => prepared_main_markers_absent ladder top square readsMembership allOrdinals hasOmega
      hostReading cutoff object objectBound prepared mainEnumeration inFirst)
  exact ⟨sample,full,enumeration,inSecond,below,proper,window,common,supported⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
