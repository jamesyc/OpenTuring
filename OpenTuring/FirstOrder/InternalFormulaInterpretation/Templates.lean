module
public import OpenTuring.FirstOrder.RelationalCodeInclusion
public import OpenTuring.FirstOrder.FormulaInterpretation

/-! Internally recognized relation templates. A template is a target
semiformula with exactly the source argument scope and no free parameters.
Actual atom translation uses the existing internal bound substitution. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

structure Templates (Source Target : Language)
    [Source.Encodable] [Source.LORDefinable] [Target.Encodable] [Target.LORDefinable]
    (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] where
  code : V → V → V
  graph : 𝚺ᴬ₁.Semisentence 3
  defined : 𝚺ᴬ₁-Function₂ code via graph
  formed {arity symbol} : Source.IsRel arity symbol → IsSemiformula Target arity (code arity symbol)
  closed {arity symbol} : Source.IsRel arity symbol → shift Target (code arity symbol) = code arity symbol

namespace Templates

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

instance code_definable (templates : Templates S T V) : 𝚺ᴬ₁-Function₂ templates.code :=
  templates.defined.to_definable

instance code_definable' (templates : Templates S T V) (Γ n) :
    Γᴬ_[n+1]-Function₂ templates.code := (code_definable templates).of_sigmaOne

noncomputable def atom (templates : Templates S T V) (arity symbol arguments : V) : V :=
  subst T arguments (templates.code arity symbol)

noncomputable def atomGraph (templates : Templates S T V) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “out arity symbol arguments. ∃ template, !templates.graph template arity symbol ∧
    !(substsGraph T) out arguments template”

instance atom_defined (templates : Templates S T V) :
    𝚺ᴬ₁-Function₃ templates.atom via templates.atomGraph := .mk fun v => by
  simp [atomGraph,atom,templates.defined.iff,subst.defined.iff]

instance atom_definable (templates : Templates S T V) : 𝚺ᴬ₁-Function₃ templates.atom :=
  (atom_defined templates).to_definable

instance atom_definable' (templates : Templates S T V) (Γ n) :
    Γᴬ_[n+1]-Function₃ templates.atom := (atom_definable templates).of_sigmaOne

variable [RelationalLanguage S V] (templates : Templates S T V)

theorem atom_formed {scope arity symbol arguments : V} (recognized : S.IsRel arity symbol)
    (formed : IsSemitermVec S arity scope arguments) :
    IsSemiformula T scope (templates.atom arity symbol arguments) :=
  (templates.formed recognized).subst (RelationalCodeInclusion.termVec formed)

theorem atom_isUFormula {arity symbol arguments : V} (recognized : S.IsRel arity symbol)
    (formed : IsUTermVec S arity arguments) :
    IsUFormula T (templates.atom arity symbol arguments) :=
  (templates.atom_formed recognized formed.isSemitermVec).isUFormula

theorem atom_shift {arity symbol arguments : V} (recognized : S.IsRel arity symbol)
    (formed : IsUTermVec S arity arguments) :
    templates.atom arity symbol (termShiftVec S arity arguments) =
      shift T (templates.atom arity symbol arguments) := by
  rw [atom,atom,RelationalCodeInclusion.termShiftVec_eq (T := T) formed,
    shift_substs (templates.formed recognized) (RelationalCodeInclusion.termVec formed.isSemitermVec),
    templates.closed recognized]

theorem atom_subst {arity symbol arguments scope target values : V}
    (recognized : S.IsRel arity symbol) (formed : IsSemitermVec S arity scope arguments)
    (replacement : IsSemitermVec S scope target values) :
    templates.atom arity symbol (termSubstVec S arity values arguments) =
      subst T values (templates.atom arity symbol arguments) := by
  rw [atom,atom,RelationalCodeInclusion.termSubstVec_eq (T := T) values formed.isUTerm,
    substs_substs (templates.formed recognized) (RelationalCodeInclusion.termVec replacement)
      (RelationalCodeInclusion.termVec formed)]

end Templates
end OpenTuring.FirstOrder.InternalFormulaInterpretation
