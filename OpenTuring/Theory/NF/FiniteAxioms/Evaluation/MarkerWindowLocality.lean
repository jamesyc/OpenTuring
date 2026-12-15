module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstColors
public import OpenTuring.SetTheory.Recursion.NaturalWindowPrepend

/-! The exact marker windows in the first colouring. With R = 5*q+6,
the lower set is evaluated at R+1 and the upper set at R+2. Their four
frame levels and all code-dependent choices are independent of a changed
initial marker, whenever the common tail contains the stated interval. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Coding.FormulaWords
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem shift_two (position : N) : NaturalOffsets.shift 2 position.val = (position+2).val := by
  rw [NaturalOffsets.shift_value 2 position (by simp [NaturalOffsets.permitted])]
  simp [NaturalOffsets.move]

theorem marker_window_agrees {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) (cutoff : N)
    (endInside : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh left) :
    NaturalWindows.Agree left right (5*cutoff+6) ((5*cutoff+6)+1) ((5*cutoff+6)+1) :=
  NaturalWindows.prepends_agree leftPrepend rightPrepend natural (by simp) endInside

theorem lower_badPaths_same_tail (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) {cutoff code : N} (bounded : code ≤ cutoff)
    (endInside : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh left) :
    badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 1 (5*cutoff+6).val) =
      badPaths ladder top localAlgebra right code.val (NaturalOffsets.shift 1 (5*cutoff+6).val) := by
  have agreement := (marker_window_agrees leftPrepend rightPrepend natural cutoff endInside).mono
    (InternalAtoms.term_radius_le bounded)
  simpa only [NaturalOffsets.shift_one] using badPaths_local ladder top localAlgebra agreement

theorem upper_badPaths_same_tail (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) {cutoff code : N} (bounded : code ≤ cutoff)
    (endInside : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh left) :
    badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 2 (5*cutoff+6).val) =
      badPaths ladder top localAlgebra right code.val (NaturalOffsets.shift 2 (5*cutoff+6).val) := by
  have agreement := (marker_window_agrees leftPrepend rightPrepend natural cutoff endInside).shifted
    (offset := 1) (childRadius := 5*code+5) (by
      simpa only [show (1 : Int).natAbs = 1 by rfl,Nat.cast_one,InternalAtoms.radius] using InternalAtoms.next_term_radius_le bounded)
  simpa only [shift_two,NaturalOffsets.move_one,add_assoc,one_add_one_eq_two] using
    badPaths_local ladder top localAlgebra agreement

theorem firstColor_lower_constancy (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) {cutoff code : N} (below : code < cutoff)
    (endInside : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh left)
    (same : firstColor ladder top localAlgebra membership membershipDefined left cutoff.val (5*cutoff+6).val =
      firstColor ladder top localAlgebra membership membershipDefined right cutoff.val (5*cutoff+6).val) :
    first ∈ badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 1 (5*cutoff+6).val) ↔
      second ∈ badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 1 (5*cutoff+6).val) := by
  have bits := firstColor_lower ladder top localAlgebra membership membershipDefined same
  rw [leftPrepend.head,rightPrepend.head] at bits
  have read := markerSet_bit_iff ladder top localAlgebra bits ((lt_iff_mem _ _).mp below)
  rw [←lower_badPaths_same_tail ladder top localAlgebra leftPrepend rightPrepend natural (le_of_lt below) endInside] at read
  exact read

theorem firstColor_upper_constancy (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {first second tail left right : V}
    (leftPrepend : Prepends first tail left) (rightPrepend : Prepends second tail right)
    (natural : lh tail ∈ (ω : V)) {cutoff code : N} (below : code < cutoff)
    (endInside : ((5*cutoff+6)+1+(5*cutoff+6)).val ∈ lh left)
    (same : firstColor ladder top localAlgebra membership membershipDefined left cutoff.val (5*cutoff+6).val =
      firstColor ladder top localAlgebra membership membershipDefined right cutoff.val (5*cutoff+6).val) :
    first ∈ badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 2 (5*cutoff+6).val) ↔
      second ∈ badPaths ladder top localAlgebra left code.val (NaturalOffsets.shift 2 (5*cutoff+6).val) := by
  have bits := firstColor_upper ladder top localAlgebra membership membershipDefined same
  rw [leftPrepend.head,rightPrepend.head] at bits
  have read := markerSet_bit_iff ladder top localAlgebra bits ((lt_iff_mem _ _).mp below)
  rw [←upper_badPaths_same_tail ladder top localAlgebra leftPrepend rightPrepend natural (le_of_lt below) endInside] at read
  exact read

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
