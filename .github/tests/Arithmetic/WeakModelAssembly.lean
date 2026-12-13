module
import OpenTuring.ClassicalProof.Arithmetic.ModelTheory

/-! Construct a selected-induction model without full PA or coded recursion. -/

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models
  OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
  OpenTuring.Arithmetic.Model.PA.Axioms OpenTuring.Arithmetic.Model.PA.Coding
  OpenTuring.Theory.ZF.Axioms

open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Translation

universe u

example {A : Type u} [L_arith.Structure A] (laws : BasicLaws A) :
    A ⊨ basicTheory := laws.to_model

example {A : Type u} [L_arith.Structure A] (family : InductionFamily)
    (laws : BasicLaws A) (induction : family.Holds A) :
    A ⊨ withInduction family := model_of_capabilities laws induction

example {M : Type u} [PAStructure M] [ArithmeticLaws M]
    {admitted : OpenTuring.ClassicalProof.PAFormula → Prop} [FormulaInduction M admitted]
    (family : InductionFamily)
    (included : ∀ n (φ : L_arith.BoundedFormula Empty (n + 1)),
      family n φ → admitted (bfToPA φ)) : PAM M ⊨ withInduction family :=
  models_withInduction_pam family included

example {M : Type u} [PAStructure M] [ArithmeticLaws M] :
    PAM M ⊨ basicTheory := basicLaws_pam.to_model

/-- An empty induction language needs no named induction instance at all. -/
example {M : Type u} [PAStructure M] [ArithmeticLaws M] :
    PAM M ⊨ withInduction (fun _ _ => False) :=
  model_of_capabilities basicLaws_pam (fun _ _ impossible => impossible.elim)

/-- Transferring the chosen induction language does not require the six laws. -/
example {M : Type u} [PAStructure M]
    {admitted : OpenTuring.ClassicalProof.PAFormula → Prop} [FormulaInduction M admitted]
    (family : InductionFamily)
    (included : ∀ n (φ : L_arith.BoundedFormula Empty (n + 1)),
      family n φ → admitted (bfToPA φ)) : family.Holds (PAM M) :=
  inductionFamily_of_named family included
