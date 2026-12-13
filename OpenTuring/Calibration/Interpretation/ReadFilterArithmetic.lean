module
public import OpenTuring.Calibration.Interpretation.ArithmeticTemplateSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Logic.Membership (UncheckedSetFormula)
open OpenTuring.Logic.FirstOrder.Expanded (GuardedArithmeticBase GuardedArithmeticModel OmegaDomain)
open OpenTuring.Arithmetic.Interpretation (Reads)

variable {A : Type} [Tarski.Structure FilterLanguage A] [Tarski.Structure.Eq FilterLanguage A]
variable (C : FilterModel A)
variable {base : Prop} [GuardedArithmeticBase C.mem base]
variable {laws : GuardedArithmeticModel C.mem (fun _ _ => False) base} {inhabited : Nonempty C.Domain}
variable (D : OmegaDomain laws inhabited)

/-- In the graph structure, the arithmetic templates read the model's
named natural numbers through a surjection defined on the whole algebra. -/
theorem reads_filter_arithmetic (marker : A) (default : C.Representative) :
    letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
    Reads filterInterpretation marker (readValue C D) := by
  letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
  refine ⟨readValue_surjective C D,fun _ => trivial,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    have scope : UncheckedSetFormula.Scoped 2 (UncheckedSetFormula.eq 1 0) := UncheckedSetFormula.scope_eq (by decide) (by decide)
    change (markedTemplate 2 (UncheckedSetFormula.eq 1 0)).Evalb (marker :> ![x,y]) ↔
      readValue C D x = readValue C D y
    rw [markedTemplate_eval C D _ scope _ marker default,UncheckedSetFormula.holds_eq C.mem 2 1 0 _ _ (by decide) (by decide)]
    simp only [naturalLevels,show 1 < 2 by decide,show 0 < 2 by decide,↓reduceDIte]
    exact Subtype.ext_iff.symm
  · intro x y
    have scope : UncheckedSetFormula.Scoped 2 (UncheckedSetFormula.mem 1 0) := UncheckedSetFormula.scope_mem (by decide) (by decide)
    change (markedTemplate 2 (UncheckedSetFormula.mem 1 0)).Evalb (marker :> ![x,y]) ↔
      readValue C D x < readValue C D y
    rw [markedTemplate_eval C D _ scope _ marker default,UncheckedSetFormula.holds_mem C.mem 2 1 0 _ _ (by decide) (by decide)]
    simp [naturalLevels]; rfl
  · intro x
    have scope : UncheckedSetFormula.Scoped 1 (UncheckedSetFormula.numeral 0 0) := UncheckedSetFormula.scope_numeral _ (by decide)
    change (markedTemplate 1 (UncheckedSetFormula.numeral 0 0)).Evalb (marker :> ![x]) ↔ readValue C D x = 0
    rw [markedTemplate_eval C D _ scope _ marker default,UncheckedSetFormula.holds_numeral _ (by decide)]
    change OpenTuring.SetTheory.Arithmetic.Numeral (laws.squareContext inhabited).mem 0 _ ↔ _
    rw [(laws.squareContext inhabited).numeral_def]
    simp only [naturalLevels,show 0 < 1 by decide,↓reduceDIte]
    change (readValue C D x).val = (0 : D.Points).val ↔ _
    exact Subtype.ext_iff.symm
  · intro x
    have scope : UncheckedSetFormula.Scoped 1 (UncheckedSetFormula.numeral 1 0) := UncheckedSetFormula.scope_numeral _ (by decide)
    change (markedTemplate 1 (UncheckedSetFormula.numeral 1 0)).Evalb (marker :> ![x]) ↔ readValue C D x = 1
    rw [markedTemplate_eval C D _ scope _ marker default,UncheckedSetFormula.holds_numeral _ (by decide)]
    change OpenTuring.SetTheory.Arithmetic.Numeral (laws.squareContext inhabited).mem 1 _ ↔ _
    rw [(laws.squareContext inhabited).numeral_def]
    simp only [naturalLevels,show 0 < 1 by decide,↓reduceDIte]
    change (readValue C D x).val = (1 : D.Points).val ↔ _
    exact Subtype.ext_iff.symm
  · intro a b out
    have scope : UncheckedSetFormula.Scoped 3 (UncheckedSetFormula.addition 2 1 0) :=
      UncheckedSetFormula.scope_addition (by decide) (by decide) (by decide)
    change (markedTemplate 3 (UncheckedSetFormula.addition 2 1 0)).Evalb (marker :> ![a,b,out]) ↔
      readValue C D a + readValue C D b = readValue C D out
    rw [markedTemplate_eval C D _ scope _ marker default,UncheckedSetFormula.holds_addition (by decide) (by decide) (by decide)]
    simp only [naturalLevels,show 0 < 3 by decide,show 1 < 3 by decide,show 2 < 3 by decide,↓reduceDIte]
    exact (D.add_result _ _ _).trans (eq_comm.trans Subtype.ext_iff.symm)
  · intro a b out
    have scope : UncheckedSetFormula.Scoped 3 (UncheckedSetFormula.multiplication 2 1 0) :=
      UncheckedSetFormula.scope_multiplication (by decide) (by decide) (by decide)
    change (markedTemplate 3 (UncheckedSetFormula.multiplication 2 1 0)).Evalb (marker :> ![a,b,out]) ↔
      readValue C D a * readValue C D b = readValue C D out
    rw [markedTemplate_eval C D _ scope _ marker default,
      UncheckedSetFormula.holds_multiplication (by decide) (by decide) (by decide)]
    simp only [naturalLevels,show 0 < 3 by decide,show 1 < 3 by decide,show 2 < 3 by decide,↓reduceDIte]
    exact (D.mul_result _ _ _).trans (eq_comm.trans Subtype.ext_iff.symm)

end OpenTuring.Calibration
