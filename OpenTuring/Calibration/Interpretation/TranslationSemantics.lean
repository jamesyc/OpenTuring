module
public import OpenTuring.Calibration.Interpretation.ReadFilterArithmetic
public import OpenTuring.Calibration.Interpretation.GraphTranslation
public import OpenTuring.Arithmetic.Interpretation.CompanionSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded (GuardedArithmeticBase GuardedArithmeticModel OmegaDomain)
open OpenTuring.Arithmetic.Interpretation

variable {A : Type} [Nonempty A] [Tarski.Structure FilterLanguage A] [Tarski.Structure.Eq FilterLanguage A]
variable (C : FilterModel A)
variable {base : Prop} [GuardedArithmeticBase C.mem base]
variable {laws : GuardedArithmeticModel C.mem (fun _ _ => False) base} {inhabited : Nonempty C.Domain}
variable (D : OmegaDomain laws inhabited)

theorem translatedSentence_reads (φ : ArithmeticSentence) (default : C.Representative) :
    letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
    A↓[GraphLanguage] ⊧ translatedSentence φ ↔ φ.Evalb (![] : Fin 0 → D.Points) := by
  letI := OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)
  exact Companion.models_translated (ι := filterInterpretation) (readValue C D) ⟨default.val.val,trivial⟩
    (fun a _ => reads_filter_arithmetic C D a default) φ

end OpenTuring.Calibration
