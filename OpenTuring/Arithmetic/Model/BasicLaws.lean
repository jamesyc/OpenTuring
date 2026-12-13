/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.OperationLaws
public import OpenTuring.FirstOrder.FiniteParameters
public import OpenTuring.Arithmetic.Model.Semantics

/-! The elementary arithmetic equations, without an induction principle. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-- Axiom `∀ x, S x ≠ 0`. -/
def axSuccNeZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tSucc (bvarA 0)) tZero).not

/-- Axiom `∀ x y, S x = S y → x = y`. -/
def axSuccInj : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (eqFA (tSucc (bvarA 0)) (tSucc (bvarA 1))).imp (eqFA (bvarA 0) (bvarA 1))

/-- Axiom `∀ x, x + 0 = x`. -/
def axAddZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tAdd (bvarA 0) tZero) (bvarA 0))

/-- Axiom `∀ x y, x + S y = S (x + y)`. -/
def axAddSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tAdd (bvarA 0) (tSucc (bvarA 1))) (tSucc (tAdd (bvarA 0) (bvarA 1)))

/-- Axiom `∀ x, x * 0 = 0`. -/
def axMulZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tMul (bvarA 0) tZero) tZero)

/-- Axiom `∀ x y, x * S y = x * y + x`. -/
def axMulSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tMul (bvarA 0) (tSucc (bvarA 1))) (tAdd (tMul (bvarA 0) (bvarA 1)) (bvarA 0))

/-- The elementary arithmetic laws required by a caller, without any induction assumption. -/
abbrev BasicLaws (A : Type*) [L_arith.Structure A] : Prop :=
  OpenTuring.Arithmetic.OperationLaws (zeroA A) (succA A) (addA A) (mulA A)

/-- The six elementary arithmetic sentences. Additional axioms are supplied separately. -/
inductive IsBasicAxiom : L_arith.Sentence → Prop
  | succNeZero : IsBasicAxiom axSuccNeZero
  | succInj : IsBasicAxiom axSuccInj
  | addZero : IsBasicAxiom axAddZero
  | addSucc : IsBasicAxiom axAddSucc
  | mulZero : IsBasicAxiom axMulZero
  | mulSucc : IsBasicAxiom axMulSucc

def basicTheory : L_arith.Theory := { φ | IsBasicAxiom φ }

namespace BasicLaws
variable {A : Type*} [L_arith.Structure A]

theorem of_model (model : A ⊨ basicTheory) : BasicLaws A := by
  have h₁ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.succNeZero
  have h₂ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.succInj
  have h₃ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.addZero
  have h₄ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.addSucc
  have h₅ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.mulZero
  have h₆ := @Theory.realize_sentence_of_mem _ A _ basicTheory model _ IsBasicAxiom.mulSucc
  simp only [Sentence.Realize, Formula.Realize, axSuccNeZero, axSuccInj, axAddZero,
    axAddSucc, axMulZero, axMulSucc, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, eqFA,
    BoundedFormula.realize_bdEqual, realize_tSucc, realize_tZero, realize_tAdd,
    realize_tMul, bvarA, Term.realize_var] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simpa [Fin.snoc] using h₁ x
  · intro x y eq; simpa [Fin.snoc] using h₂ x y (by simpa [Fin.snoc] using eq)
  · intro x; simpa [Fin.snoc] using h₃ x
  · intro x y; simpa [Fin.snoc] using h₄ x y
  · intro x; simpa [Fin.snoc] using h₅ x
  · intro x y; simpa [Fin.snoc] using h₆ x y

/-- Assemble the elementary theory from its operation laws, without induction. -/
theorem to_model (laws : BasicLaws A) : A ⊨ basicTheory := by
  rw [Theory.model_iff]
  intro φ member
  cases member with
  | succNeZero =>
    simpa [Sentence.Realize, Formula.Realize, axSuccNeZero, eqFA, bvarA, Fin.snoc]
      using laws.succ_ne_zero
  | succInj =>
    simpa [Sentence.Realize, Formula.Realize, axSuccInj, eqFA, bvarA, Fin.snoc]
      using (fun (x y : A) => laws.succ_inj (x := x) (y := y))
  | addZero =>
    simpa [Sentence.Realize, Formula.Realize, axAddZero, eqFA, bvarA, Fin.snoc]
      using laws.add_zero
  | addSucc =>
    simpa [Sentence.Realize, Formula.Realize, axAddSucc, eqFA, bvarA, Fin.snoc]
      using laws.add_succ
  | mulZero =>
    simpa [Sentence.Realize, Formula.Realize, axMulZero, eqFA, bvarA, Fin.snoc]
      using laws.mul_zero
  | mulSucc =>
    simpa [Sentence.Realize, Formula.Realize, axMulSucc, eqFA, bvarA, Fin.snoc]
      using laws.mul_succ

theorem models_iff : A ⊨ basicTheory ↔ BasicLaws A :=
  ⟨of_model, to_model⟩

end BasicLaws
end OpenTuring.Arithmetic.Model
