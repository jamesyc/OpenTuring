module
public import OpenTuring.SetTheory.Recursion.NaturalWindows
public import OpenTuring.SetTheory.Coding.SetSequencePrepend

/-! Changing the initial marker leaves every interval strictly above
position zero literally unchanged. This uses the full internal interval
and internally finite represented tails. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalWindows
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open OpenTuring.SetTheory.Coding.FormulaWords
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem prepends_agree {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) {radius center : N} (above : radius < center)
    (endInside : (center+radius).val ∈ lh left) : Agree left right radius center center := by
  have lengths : lh right = lh left := rightPrepend.length.trans leftPrepend.length.symm
  have leftNatural : lh left ∈ (ω : V) := leftPrepend.length.symm ▸ ω_succ_closed natural
  refine ⟨leftNatural,lengths.symm ▸ leftNatural,le_of_lt above,le_of_lt above,
    endInside,lengths.symm ▸ endInside,?_⟩
  intro source target inside aligned
  have same : source = target := add_right_cancel aligned
  subst target
  have sourceIn : source.val ∈ lh left := by
    rcases lt_or_eq_of_le inside.1 with smaller | equal
    · exact (IsOrdinal.nat leftNatural).toIsTransitive.mem_trans
        ((lt_iff_mem _ _).mp smaller) endInside
    · exact equal.symm ▸ endInside
  have nonzero : source.val ≠ (0 : V) := by
    intro zero
    have sourceZero : source = (0 : N) := by
      apply DirectTranslation.Model.ext
      simpa using zero
    exact (not_le_of_gt above) (by simpa only [sourceZero,zero_add] using inside.2)
  have tailIndex : source.val ∈ succ (lh tail) := leftPrepend.length ▸ sourceIn
  rcases (cases_mem_succ_nat natural).2 source.val tailIndex with atHead | ⟨index,indexIn,atTail⟩
  · exact (nonzero atHead).elim
  · rw [atTail,leftPrepend.tail index indexIn,rightPrepend.tail index indexIn]

end OpenTuring.SetTheory.Recursion.NaturalWindows
