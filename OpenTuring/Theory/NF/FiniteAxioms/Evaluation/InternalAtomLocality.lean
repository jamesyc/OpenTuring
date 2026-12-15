module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms

/-! Atom locality with the exact affine radius 5*i+6. The additional one
position pays for the set argument of a membership atom. Coordinates of an
atom are bounded by, and need not be strictly below, its code. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega)
open OpenTuring.SetTheory.Recursion
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def radius (code : N) : N := 5*code+6

theorem radius_eq (code : N) : radius code = LocalWindows.radius 5 code+1 := by
  unfold radius LocalWindows.radius
  rw [add_assoc]
  congr 1

theorem radius_mono {first second : N} (bound : first ≤ second) : radius first ≤ radius second := by
  rw [radius_eq,radius_eq]
  exact NaturalWindows.add_on_right (LocalWindows.radius_mono 5 bound) 1

theorem one_le_radius (code : N) : (1 : N) ≤ radius code := by
  rw [radius_eq]
  simp

theorem term_radius_le {term code : N} (bound : term ≤ code) : 5*term+5 ≤ radius code :=
  (LocalWindows.radius_mono 5 bound).trans (by rw [radius_eq]; simp)

theorem next_term_radius_le {term code : N} (bound : term ≤ code) : (5*term+5)+1 ≤ radius code := by
  rw [radius_eq]
  exact NaturalWindows.add_on_right (LocalWindows.radius_mono 5 bound) 1

theorem term_at_center_agrees (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right : V} {code center other term : N}
    (agreement : NaturalWindows.Agree left right (radius code) center other) (bounded : term ≤ code) :
    InternalEvaluation.eval localAlgebra left term.val center.val =
      InternalEvaluation.eval localAlgebra right term.val other.val :=
  InternalEvaluation.eval_local localAlgebra left right term center other (agreement.mono (term_radius_le bounded))

theorem term_at_next_agrees (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right : V} {code center other term : N}
    (agreement : NaturalWindows.Agree left right (radius code) center other) (bounded : term ≤ code) :
    InternalEvaluation.eval localAlgebra left term.val (NaturalOffsets.shift 1 center.val) =
      InternalEvaluation.eval localAlgebra right term.val (NaturalOffsets.shift 1 other.val) := by
  have shifted : NaturalWindows.Agree left right (5*term+5)
      (NaturalOffsets.move 1 center) (NaturalOffsets.move 1 other) :=
    agreement.shifted (offset := 1) (by
      simpa only [show (1 : Int).natAbs = 1 by rfl,Nat.cast_one] using next_term_radius_le bounded)
  simpa only [NaturalOffsets.shift_one,NaturalOffsets.move_one] using
    InternalEvaluation.eval_local localAlgebra left right term
      (NaturalOffsets.move 1 center) (NaturalOffsets.move 1 other) shifted

theorem truth_forward (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) {left right : V} {code center other : N}
    (agreement : NaturalWindows.Agree left right (radius code) center other)
    (holds : truth localAlgebra membership left code.val center.val) :
    truth localAlgebra membership right code.val other.val := by
  have rightInside : other.val ∈ lh right := agreement.right_mem (by simp)
  rcases holds with ⟨first,second,same,_,_,holds⟩ | ⟨first,second,same,_,holds⟩
  · have decoded : code = Tags.evenCode first second := by
      apply DirectTranslation.Model.ext
      simpa only [memberCode_value] using same
    have bounds : first ≤ code ∧ second ≤ code := by simpa only [decoded] using Tags.evenCode_coordinates first second
    have firstEqual := term_at_center_agrees localAlgebra agreement bounds.1
    have secondEqual := term_at_next_agrees localAlgebra agreement bounds.2
    have neighbors := agreement.shift_entries (offset := 1) (by
      simpa only [show (1 : Int).natAbs = 1 by rfl,Nat.cast_one] using one_le_radius code)
    refine .inl ⟨first,second,same,rightInside,neighbors.2.1,?_⟩
    rw [←agreement.centers,←neighbors.2.2,←firstEqual,←secondEqual]
    exact holds
  · have decoded : code = Tags.oddCode first second := by
      apply DirectTranslation.Model.ext
      simpa only [equalCode_value] using same
    have bounds : first ≤ code ∧ second ≤ code := by simpa only [decoded] using Tags.oddCode_coordinates first second
    have firstEqual := term_at_center_agrees localAlgebra agreement bounds.1
    have secondEqual := term_at_center_agrees localAlgebra agreement bounds.2
    exact .inr ⟨first,second,same,rightInside,firstEqual.symm.trans (holds.trans secondEqual)⟩

theorem truth_local (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) {left right : V} {code center other : N}
    (agreement : NaturalWindows.Agree left right (5*code+6) center other) :
    truth localAlgebra membership left code.val center.val ↔ truth localAlgebra membership right code.val other.val :=
  ⟨truth_forward localAlgebra membership agreement,truth_forward localAlgebra membership agreement.symm⟩

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
