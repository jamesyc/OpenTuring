module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtomTruthSets

/-! A common bounded truth predicate on an interval of positions. This
interface records equality of actual atomic evaluations, independently of
the combinatorial construction producing the interval. Its readback rules
retain the presence checks required by local evaluation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

def WindowTruth (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (placement : V)
    (cutoff lower upper : N) (truth : N → Prop) : Prop :=
  ∀ {atom : N}, atom < cutoff → ∀ {center : N}, lower ≤ center → center ≤ upper →
    (truth atom ↔ InternalAtoms.truth localAlgebra membership placement atom.val center.val)

namespace WindowTruth

variable {localAlgebra : LocalEvaluation.LocalAlgebra V}
variable {membership : V → V → V → V → Prop} {placement : V}
variable {cutoff lower upper : arithmeticTranslation.Model V}
variable {truth : arithmeticTranslation.Model V → Prop}

theorem restrict (common : WindowTruth localAlgebra membership placement cutoff lower upper truth)
    {left right : N} (leftIn : lower ≤ left) (rightIn : right ≤ upper) :
    WindowTruth localAlgebra membership placement cutoff left right truth :=
  fun {_} bounded {_} after before => common bounded (le_trans leftIn after) (le_trans before rightIn)

theorem cutoff_mono (common : WindowTruth localAlgebra membership placement cutoff lower upper truth)
    {smaller : N} (below : smaller ≤ cutoff) :
    WindowTruth localAlgebra membership placement smaller lower upper truth :=
  fun {_} bounded {_} after before => common (lt_of_lt_of_le bounded below) after before

theorem equal (common : WindowTruth localAlgebra membership placement cutoff lower upper truth)
    (first second : N) (bounded : Tags.oddCode first second < cutoff)
    {center : N} (after : lower ≤ center) (before : center ≤ upper)
    (inside : center.val ∈ lh placement) :
    truth (Tags.oddCode first second) ↔
      InternalEvaluation.eval localAlgebra placement first.val center.val =
        InternalEvaluation.eval localAlgebra placement second.val center.val := by
  rw [common bounded after before,InternalAtoms.truth_equal]
  exact and_iff_right inside

theorem member (common : WindowTruth localAlgebra membership placement cutoff lower upper truth)
    (first second : N) (bounded : Tags.evenCode first second < cutoff)
    {center : N} (after : lower ≤ center) (before : center ≤ upper)
    (inside : center.val ∈ lh placement)
    (next : NaturalOffsets.shift 1 center.val ∈ lh placement) :
    truth (Tags.evenCode first second) ↔
      membership (znth placement center.val) (znth placement (NaturalOffsets.shift 1 center.val))
        (InternalEvaluation.eval localAlgebra placement first.val center.val)
        (InternalEvaluation.eval localAlgebra placement second.val (NaturalOffsets.shift 1 center.val)) := by
  rw [common bounded after before,InternalAtoms.truth_member]
  exact (and_iff_right inside).trans (and_iff_right next)

theorem positions (common : WindowTruth localAlgebra membership placement cutoff lower upper truth)
    {atom first second : N} (bounded : atom < cutoff)
    (firstAfter : lower ≤ first) (firstBefore : first ≤ upper)
    (secondAfter : lower ≤ second) (secondBefore : second ≤ upper) :
    InternalAtoms.truth localAlgebra membership placement atom.val first.val ↔
      InternalAtoms.truth localAlgebra membership placement atom.val second.val :=
  (common bounded firstAfter firstBefore).symm.trans (common bounded secondAfter secondBefore)

theorem of_truthSets (membershipDefined : ℒₛₑₜ-relation₄[V] membership) (truthSet : V)
    (same : ∀ center : N, lower ≤ center → center ≤ upper →
      truthSet = InternalAtoms.truthSet localAlgebra membership membershipDefined placement cutoff.val center.val) :
    WindowTruth localAlgebra membership placement cutoff lower upper (fun atom => atom.val ∈ truthSet) := by
  intro atom bounded center after before
  change atom.val ∈ truthSet ↔ _
  rw [same center after before,InternalAtoms.mem_truthSet]
  exact and_iff_right ((lt_iff_mem atom cutoff).mp bounded)

end WindowTruth
end OpenTuring.Theory.NF.FiniteAxioms.Evaluation
