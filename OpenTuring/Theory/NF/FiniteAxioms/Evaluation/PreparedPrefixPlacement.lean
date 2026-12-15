module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedMainTruth
public import OpenTuring.SetTheory.Classes.PreparedSampleExtensions
import Mathlib.Tactic.Ring

/-! The actual auxiliary placement used to bound canonical indices. It
contains a hosted initial block, the dividing ordinal, and every entry of
the already constructed full sample, including its two spare entries. -/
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

theorem prepared_prefix_placement {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x)
    {host admitted : A} {table first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point) (cutoff : N)
    (prepared : square.PreparationWitness host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (SupportedAlgebra.firstGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      table first second dividing)
    {fullSample full : Point}
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full)
    (inSecond : OpenTuring.SetTheory.Membership.Subset square.mem fullSample.val second) :
    ∃ sample placement : Point,
      OrdinalSample.Enumerates (5*(5*cutoff+6)+13).val sample placement ∧
      OpenTuring.SetTheory.Membership.Subset square.mem sample.val first ∧
      sample ⊆ (top : Point) ∧ (∀ point ∈ sample, point ≠ 0) ∧
      (znth placement (2*(5*cutoff+6)+4).val).val = dividing ∧
      (∀ index : N, index < 3*(5*cutoff+6)+8 →
        znth placement (2*(5*cutoff+6)+5+index).val = znth full index.val) ∧
      (∀ index : N, index < 2*(5*cutoff+6)+4 →
        square.mem (znth placement index.val).val dividing) := by
  obtain ⟨sample,placement,enumerates,inFirst,bounded,proper,atDividing,tail,initial⟩ :=
    prepared.prefix_inner_enumeration square readsMembership allOrdinals hostReading enumeration inSecond (2*(5*cutoff+6)+4)
  have totalLength : (2*(5*cutoff+6)+4)+1+(3*(5*cutoff+6)+8) = 5*(5*cutoff+6)+13 := by ring
  have tailOffset : (2*(5*cutoff+6)+4)+1 = 2*(5*cutoff+6)+5 := by ring
  rw [totalLength] at enumerates
  rw [tailOffset] at tail
  exact ⟨sample,placement,enumerates,inFirst,
    (fun point inside => (readsMembership point.val (top : Point).val).mp (bounded point inside)),
    proper,atDividing,tail,initial⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
