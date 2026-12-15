module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousMainTruth
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedPlacementWindows
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedColorings
public import OpenTuring.SetTheory.Classes.TransitiveClassHostedSamples
import Mathlib.Tactic.Ring

/-! Construct the actual main placement and one common bounded truth
set from the two-stage preparation. The internally finite sequence is
chosen from the hosted samples in the second homogeneous set. -/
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

theorem prepared_main_truth {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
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
          (mainPlacement full cutoff) cutoff.val (5*cutoff+6).val) := by
  have secondOrdinals (point : V) (inside : square.mem point second) : IsOrdinal point :=
    square.ordinal_native readsMembership (prepared.2.1 point (prepared.2.2.2.2.2.1 point inside).1).1
  obtain ⟨sample,full,enumeration,inSecond⟩ :=
    prepared.2.2.2.2.2.2.1.increasing_inner square readsMembership hostReading secondOrdinals
      (3*(5*cutoff+6)+8).val (model_mem_omega _)
  have inFirst : OpenTuring.SetTheory.Membership.Subset square.mem sample.val first :=
    fun point inside => (prepared.2.2.2.2.2.1 point (inSecond point inside)).1
  have below : sample ⊆ (top : Point) := fun point inside =>
    (readsMembership point.val (top : Point).val).mp
      (prepared.1 point.val (inFirst point.val ((readsMembership point.val sample.val).mpr inside)))
  have proper : ∀ point ∈ sample, point ≠ 0 := by
    intro point inside zero
    have nonzero := (prepared.2.1 point.val
      (inFirst point.val ((readsMembership point.val sample.val).mpr inside))).2
    apply nonzero
    apply (square.empty_unique point.val).mp
    intro object contains
    have emptyPoint : point.val = (∅ : V) := by rw [zero]; exact TransitiveClass.empty_val
    exact not_mem_empty (emptyPoint ▸ (readsMembership object point.val).mp contains)
  have mainEnumeration := mainPlacement_enumerates cutoff enumeration
  have mainSub := mainPlacement_subset cutoff enumeration
  have room : (5 : N) ≤ 2*(5*cutoff+6) := by
    rw [show 2*(5*cutoff+6) = 10*cutoff+12 by ring]
    exact (show (5 : N) ≤ 12 by norm_num).trans (by simp)
  have endpoint : 2*(5*cutoff+6)+8 < 3*(5*cutoff+6)+6 := by
    rw [show 2*(5*cutoff+6)+8 = 10*cutoff+20 by ring,
      show 3*(5*cutoff+6)+6 = 15*cutoff+24 by ring]
    exact SampleBounds.affine_lt cutoff (by decide) (by decide)
  have window := SupportedWindow.window_of_enumeration mainEnumeration room endpoint
    (fun point inside => mem_succ_iff.mpr (.inr (below point (mainSub point inside))))
    (fun point inside => proper point (mainSub point inside))
  refine ⟨sample,full,enumeration,inSecond,below,proper,window,?_⟩
  exact main_window_truth ladder top square readsMembership (SupportedAlgebra.algebra ladder top)
    (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
    cutoff prepared.2.2.2.2.1 enumeration inFirst below

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
