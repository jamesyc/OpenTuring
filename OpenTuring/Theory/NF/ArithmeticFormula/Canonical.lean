module
public import OpenTuring.Theory.NF.ArithmeticFormula.Operations

/-! Remove auxiliary presentation parameters from the arithmetic templates.
The empty set, zero cardinal, and natural-cardinal domain are described by
fixed formulas and are unique in every NF model. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticFormula
open OpenTuring.Logic.Membership UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal

def withCanonical (body : Nat → Nat → UncheckedSetFormula) : UncheckedSetFormula :=
  someSet fun empty => someSet fun origin => someSet fun domain =>
    both (presentation empty origin domain) (body origin domain)

theorem scope_withCanonical {n : Nat} (body : Nat → Nat → UncheckedSetFormula)
    (scope : Scoped (n+3) (body (n+1) (n+2))) : Scoped n (withCanonical body) := by
  simp (disch := omega) only [withCanonical,scope_someSet,scope_both,scope_presentation,true_and]
  exact scope

def presentationEnv {V : Type u} {E : V → V → Prop}
    (env : Nat → V) (n : Nat) (data : Presentation E) : Nat → V :=
  Store.set (Store.set (Store.set env n data.empty) (n+1) data.zero) (n+2) data.domain

variable {V : Type u} {E : V → V → Prop}

theorem holds_withCanonical (model : SetModel E)
    (body : Nat → Nat → UncheckedSetFormula) (n : Nat) (env : Nat → V) (default : V) :
    holds E (withCanonical body) n env default ↔
      holds E (body (n+1) (n+2)) (n+3)
        (presentationEnv env n model.finitePresentation) default := by
  simp (disch := omega) only [withCanonical,holds_someSet,holds_both,holds_presentation,
    Store.get_set,Store.get_set_other]
  constructor
  · rintro ⟨empty,origin,domain,⟨he,hz,hd⟩,result⟩
    let data : Presentation E := ⟨empty,origin,domain,he,hz,hd⟩
    have same := data.unique model.extensional model.finitePresentation
    have he' : empty = model.finitePresentation.empty := congrArg Presentation.empty same
    have hz' : origin = model.finitePresentation.zero := congrArg Presentation.zero same
    have hd' : domain = model.finitePresentation.domain := congrArg Presentation.domain same
    simpa only [he',hz',hd',presentationEnv] using result
  · intro result
    exact ⟨model.finitePresentation.empty,model.finitePresentation.zero,
      model.finitePresentation.domain,
      ⟨model.finitePresentation.empty_spec,model.finitePresentation.zero_spec,
        model.finitePresentation.natural⟩,result⟩

end OpenTuring.Theory.NF.ArithmeticFormula
