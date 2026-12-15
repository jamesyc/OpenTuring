module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
public import OpenTuring.SetTheory.Recursion.NaturalWindowAvailability

/-! The literal evaluator equation from one full radius-three placement
window. All child guards follow from the fixed displacement bounds. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.SetTheory.Recursion
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem eval_binary_in_window (localAlgebra : LocalEvaluation.LocalAlgebra V) (placement : V)
    (tag : Fin 32) (first second center : N)
    (length : lh placement ∈ (ω : V)) (space : 3 ≤ center)
    (endpoint : (center+3).val ∈ lh placement) :
    eval localAlgebra placement (Numerical.binaryValue tag first second).val center.val =
      localAlgebra.select (tag.val : V) (Neighborhoods.graph neighborhood placement center.val)
        (eval localAlgebra placement first.val (NaturalOffsets.shift (firstOffsets tag) center.val))
        (eval localAlgebra placement second.val (NaturalOffsets.shift (secondOffsets tag) center.val)) := by
  have window := NaturalWindows.Agree.refl placement 3 center length space endpoint
  exact eval_binary localAlgebra placement tag first second (window.left_mem (by simp))
    (window.shift_entries (by simpa using (Nat.cast_le (α := N)).mpr (first_bound tag))).1
    (window.shift_entries (by simpa using (Nat.cast_le (α := N)).mpr (second_bound tag))).1

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalEvaluation
