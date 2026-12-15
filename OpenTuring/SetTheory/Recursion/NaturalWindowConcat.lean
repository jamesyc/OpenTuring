module
public import OpenTuring.SetTheory.Recursion.FoundationSequenceConcat
public import OpenTuring.SetTheory.Recursion.NaturalWindows

/-! The actual tail of a represented concatenation agrees with the
unprefixed sequence on every available internal window. The offset is an
arbitrary element of the model's full omega. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalWindows
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem val_add)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem shifted_tail_agree {joined right : V} {offset rightLength radius center : N}
    (totalSize : lh joined = (offset+rightLength).val) (rightSize : lh right = rightLength.val)
    (read : ∀ index : N, index < rightLength → znth joined (offset+index).val = znth right index.val)
    (space : radius ≤ center) (endpoint : center+radius < rightLength) :
    Agree joined right radius (offset+center) center := by
  have totalEnd : offset+center+radius < offset+rightLength := by
    calc
      offset+center+radius = (center+radius)+offset := by ac_rfl
      _ < rightLength+offset := Arithmetic.add_lt_add (center+radius) rightLength offset endpoint
      _ = offset+rightLength := add_comm _ _
  refine ⟨totalSize.symm ▸ model_mem_omega _,rightSize.symm ▸ model_mem_omega _,
    space.trans (by simp),space,totalSize.symm ▸ (lt_iff_mem _ _).mp totalEnd,
    rightSize.symm ▸ (lt_iff_mem _ _).mp endpoint,?_⟩
  intro source target inside aligned
  have targetNear := within_aligned inside aligned
  have targetIn : target < rightLength := targetNear.1.trans_lt endpoint
  have sourceEq : source = offset+target := by
    apply add_right_cancel (b := center)
    calc
      source+center = target+(offset+center) := aligned
      _ = (offset+target)+center := by ac_rfl
  rw [sourceEq]
  exact read target targetIn

theorem appended_agree {left right joined : V} {leftLength rightLength radius center : N}
    (appended : AppendedSetPrefix left right (lh right) joined)
    (leftSize : lh left = leftLength.val) (rightSize : lh right = rightLength.val)
    (space : radius ≤ center) (endpoint : center+radius < rightLength) :
    Agree joined right radius (leftLength+center) center := by
  have totalSize : lh joined = (leftLength+rightLength).val := by
    rw [appended.length,leftSize,rightSize,←val_add]
  apply shifted_tail_agree totalSize rightSize ?_ space endpoint
  intro index inside
  rw [val_add,←leftSize]
  exact appended.last index.val (rightSize.symm ▸ (lt_iff_mem _ _).mp inside)

end OpenTuring.SetTheory.Recursion.NaturalWindows
