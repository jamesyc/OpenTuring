module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtomLocality

/-! Literal locality of the represented member sets and their canonical
names. A shared full radius window identifies both actual evaluated values
and the exact target set used by canonical enumeration. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem memberSet_local (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    {left right : V} {cutoff center other object : N}
    (agreement : NaturalWindows.Agree left right (5*cutoff+6) center other) (bounded : object ≤ cutoff) :
    memberSet localAlgebra members left object.val center.val = memberSet localAlgebra members right object.val other.val := by
  have levels := agreement.shift_entries (offset := 1) (by
    simpa only [show (1 : Int).natAbs=1 by rfl,Nat.cast_one,InternalAtoms.radius] using InternalAtoms.one_le_radius cutoff)
  unfold memberSet
  rw [agreement.centers,levels.2.2,InternalAtoms.term_at_next_agrees localAlgebra agreement bounded]

theorem namedIndex_local (order : DefinableGlobalWellOrder V)
    (localAlgebra : LocalEvaluation.LocalAlgebra V) (members : V → V → V → V)
    {left right : V} {cutoff center other term object : N}
    (agreement : NaturalWindows.Agree left right (5*cutoff+6) center other)
    (termBound : term ≤ cutoff) (objectBound : object ≤ cutoff) :
    CanonicalEnumeration.index order (memberSet localAlgebra members left object.val center.val)
        (InternalEvaluation.eval localAlgebra left term.val center.val) =
      CanonicalEnumeration.index order (memberSet localAlgebra members right object.val other.val)
        (InternalEvaluation.eval localAlgebra right term.val other.val) := by
  rw [memberSet_local localAlgebra members agreement objectBound,
    InternalAtoms.term_at_center_agrees localAlgebra agreement termBound]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalIndices
