module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedCanonicalIndices
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.HomogeneousMainTruth
public import OpenTuring.SetTheory.Recursion.NaturalWindowConcat
import Mathlib.Tactic.Ring

/-! The high member set in an actual prefixed placement is literally
the upper member set in the main placement. Both equalities are obtained
from represented tail readback and full internal window locality. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prefix_members_eq_main {fullSample full extended : Point} (cutoff object : N)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+8).val fullSample full)
    (extendedSize : lh extended = (5*(5*cutoff+6)+13).val)
    (tailRead : ∀ index : N, index < 3*(5*cutoff+6)+8 →
      znth extended (2*(5*cutoff+6)+5+index).val = znth full index.val)
    (bounded : object ≤ cutoff) :
    membersAt ladder top extended (4*(5*cutoff+6)+6) object 0 =
      membersAt ladder top (MarkerColors.mainPlacement full cutoff) (2*(5*cutoff+6)) object 1 := by
  let radius : N := 5*cutoff+6
  have space : radius ≤ 2*radius+1 := by simp [two_mul]
  have endpoint : (2*radius+1)+radius < 3*radius+8 := by
    rw [show (2*radius+1)+radius = 3*radius+1 by ring]
    simpa only [Nat.cast_ofNat,Nat.cast_one] using SampleBounds.affine_lt radius
      (first := 3) (second := 3) (left := 1) (right := 8) (by decide) (by decide)
  have totalSize : lh extended = ((2*radius+5)+(3*radius+8)).val := by
    rw [show (2*radius+5)+(3*radius+8) = 5*radius+13 by ring]
    exact extendedSize
  have extendedAgreement : NaturalWindows.Agree extended full radius (4*radius+6) (2*radius+1) := by
    have agreement := NaturalWindows.shifted_tail_agree totalSize enumeration.length_eq tailRead space endpoint
    simpa only [show (2*radius+5)+(2*radius+1) = 4*radius+6 by ring] using agreement
  have before : 2*radius+1 ≤ 2*radius+5 := NaturalWindows.add_on_left (by norm_num) (2*radius)
  have mainAgreement := MarkerColors.mainPlacement_agrees cutoff (2*radius+1) enumeration space before
  have extendedEqual := CanonicalIndices.memberSet_local (SupportedAlgebra.algebra ladder top)
    (SupportedAlgebra.members ladder top) extendedAgreement bounded
  have mainEqual := CanonicalIndices.memberSet_local (SupportedAlgebra.algebra ladder top)
    (SupportedAlgebra.members ladder top) mainAgreement bounded
  rw [←memberSet_eq_membersAt ladder top extended (4*radius+6) object 0,
    ←memberSet_eq_membersAt ladder top (MarkerColors.mainPlacement full cutoff) (2*radius) object 1]
  simp only [position,Nat.cast_zero,Nat.cast_one,add_zero]
  exact extendedEqual.trans mainEqual

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
