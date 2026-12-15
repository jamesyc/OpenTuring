module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates
public import OpenTuring.FirstOrder.InternalLogicalRecursion

/-! Extend the actual relation-template substitution over internally coded
formulas using the library's shared logical recursion blueprint. Bound
variable scopes are retained at every quantifier. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

namespace Templates

noncomputable def construction (templates : Templates S T V) :
    UformulaRec1.Construction V (InternalLogicalRecursion.blueprint T templates.atomGraph) :=
  InternalLogicalRecursion.construction templates.atomGraph templates.atom (atom_defined templates)

noncomputable def formula (templates : Templates S T V) (code : V) : V :=
  templates.construction.result S 0 code

noncomputable def formulaGraph (templates : Templates S T V) : 𝚺ᴬ₁.Semisentence 2 :=
  ((InternalLogicalRecursion.blueprint T templates.atomGraph).result S).rew (Rew.subst ![#0,‘0’,#1])

instance formula_defined (templates : Templates S T V) :
    𝚺ᴬ₁-Function₁ templates.formula via templates.formulaGraph :=
  InternalLogicalRecursion.formula_defined S T (atom_defined templates)

instance formula_definable (templates : Templates S T V) : 𝚺ᴬ₁-Function₁ templates.formula :=
  (formula_defined templates).to_definable

instance formula_definable' (templates : Templates S T V) (Γ n) :
    Γᴬ_[n+1]-Function₁ templates.formula := (formula_definable templates).of_sigmaOne

variable (templates : Templates S T V)

theorem formula_rel {arity symbol arguments : V}
    (recognized : S.IsRel arity symbol) (formed : IsUTermVec S arity arguments) :
    templates.formula (^rel arity symbol arguments) = templates.atom arity symbol arguments :=
  InternalLogicalRecursion.formula_rel S T (atom_defined templates) recognized formed

theorem formula_nrel {arity symbol arguments : V}
    (recognized : S.IsRel arity symbol) (formed : IsUTermVec S arity arguments) :
    templates.formula (^nrel arity symbol arguments) = neg T (templates.atom arity symbol arguments) :=
  InternalLogicalRecursion.formula_nrel S T (atom_defined templates) recognized formed

@[simp] theorem formula_verum : templates.formula (^⊤ : V) = ^⊤ :=
  InternalLogicalRecursion.formula_verum S T (atom_defined templates)

@[simp] theorem formula_falsum : templates.formula (^⊥ : V) = ^⊥ :=
  InternalLogicalRecursion.formula_falsum S T (atom_defined templates)

theorem formula_and {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    templates.formula (p ^⋏ q) = templates.formula p ^⋏ templates.formula q :=
  InternalLogicalRecursion.formula_and S T (atom_defined templates) hp hq

theorem formula_or {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    templates.formula (p ^⋎ q) = templates.formula p ^⋎ templates.formula q :=
  InternalLogicalRecursion.formula_or S T (atom_defined templates) hp hq

theorem formula_all {p : V} (hp : IsUFormula S p) :
    templates.formula (^∀ p) = ^∀ (templates.formula p) :=
  InternalLogicalRecursion.formula_all S T (atom_defined templates) hp

theorem formula_exs {p : V} (hp : IsUFormula S p) :
    templates.formula (^∃ p) = ^∃ (templates.formula p) :=
  InternalLogicalRecursion.formula_exs S T (atom_defined templates) hp

variable [RelationalLanguage S V]

theorem formula_formed {scope code : V} (formed : IsSemiformula S scope code) :
    IsSemiformula T scope (templates.formula code) := by
  refine IsSemiformula.sigma1_structural_induction
    (P := fun scope code => IsSemiformula T scope (templates.formula code))
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ formed
  · intro scope arity symbol arguments recognized typed
    rw [templates.formula_rel recognized typed.isUTerm]
    exact templates.atom_formed recognized typed
  · intro scope arity symbol arguments recognized typed
    rw [templates.formula_nrel recognized typed.isUTerm]
    exact (templates.atom_formed recognized typed).neg
  · intro scope; simp
  · intro scope; simp
  · intro scope p q hp hq ihp ihq
    rw [templates.formula_and hp.isUFormula hq.isUFormula]
    exact IsSemiformula.and.mpr ⟨ihp,ihq⟩
  · intro scope p q hp hq ihp ihq
    rw [templates.formula_or hp.isUFormula hq.isUFormula]
    exact IsSemiformula.or.mpr ⟨ihp,ihq⟩
  · intro scope p hp ih
    rw [templates.formula_all hp.isUFormula]
    exact IsSemiformula.all.mpr ih
  · intro scope p hp ih
    rw [templates.formula_exs hp.isUFormula]
    exact IsSemiformula.exs.mpr ih

theorem formula_isUFormula {code : V} (formed : IsUFormula S code) :
    IsUFormula T (templates.formula code) := (templates.formula_formed formed.isSemiformula).isUFormula

theorem formula_neg {p : V} (formed : IsUFormula S p) :
    templates.formula (neg S p) = neg T (templates.formula p) :=
  InternalLogicalRecursion.formula_neg S T (atom_defined templates) (fun hp => templates.formula_isUFormula hp) formed

end Templates
end OpenTuring.FirstOrder.InternalFormulaInterpretation
