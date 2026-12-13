/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.FirstOrder.FiniteParameters
public import OpenTuring.Arithmetic.Model.Semantics

/-! First-order induction for a caller-selected family of arithmetic formulas. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-- Index map for replacing induction variable `n` with `n + 1` in `axInd`. -/
def indStepIdx (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases ⟨n + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)

/-- Induction axiom for `φ(p₀, ..., p_{n-1}, x)`:
`∀ p̄, (∃ z, z = 0 ∧ φ(p̄, z)) → (∀ x, φ(p̄, x) → ∀ y, y = S x → φ(p̄, y)) → ∀ x, φ(p̄, x)`. -/
def axInd {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) : L_arith.Sentence :=
  BoundedFormula.alls <|
    (BoundedFormula.ex (eqFA (bvarA (Fin.last n)) tZero ⊓ φ)).imp <|
    (BoundedFormula.all <| φ.imp <| BoundedFormula.all <|
      (eqFA (bvarA (Fin.last (n + 1))) (tSucc (bvarA ⟨n, by omega⟩))).imp
        (reindex (indStepIdx n) φ)).imp <|
    BoundedFormula.all φ

theorem realize_axInd_iff {A : Type*} [L_arith.Structure A] {n : ℕ}
    (φ : L_arith.BoundedFormula Empty (n + 1)) :
    (A ⊨ axInd φ) ↔
      ∀ ps : Fin n → A,
        φ.Realize default (Fin.snoc ps (zeroA A)) →
        (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) →
        ∀ x : A, φ.Realize default (Fin.snoc ps x) := by
  rw [Sentence.Realize, axInd, BoundedFormula.realize_alls]
  refine forall_congr' fun ps => ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, realize_reindex, eqFA, BoundedFormula.realize_bdEqual, bvarA,
    Term.realize_var, Sum.elim_inr, realize_tZero, realize_tSucc]
  have hbase : (∃ z : A, ((Fin.snoc ps z : Fin (n + 1) → A) (Fin.last n) = zeroA A) ∧
    φ.Realize default (Fin.snoc ps z)) ↔
      φ.Realize default (Fin.snoc ps (zeroA A)) := by
    constructor
    · rintro ⟨z, hz, hφ⟩
      rw [Fin.snoc_last] at hz
      rwa [← hz]
    · intro hφ
      exact ⟨zeroA A, by simp, hφ⟩
  have hstep : (∀ x : A, φ.Realize default (Fin.snoc ps x) → ∀ y : A,
      ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) (Fin.last (n + 1)) =
        succA A ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩)) →
      φ.Realize default (Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n)) ↔
      (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) :=
        by
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    constructor
    · intro h
      have h' := h (succA A x) (by simp [snoc_apply'])
      have hcomp : Fin.snoc (Fin.snoc ps x) (succA A x) ∘ indStepIdx n = Fin.snoc ps (succA A x) :=
        by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [Fin.snoc_last, snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [Fin.snoc_castSucc, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rwa [hcomp] at h'
    · intro h y hy
      rw [Fin.snoc_last] at hy
      have hcast : (Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩ = x := by
        simp [snoc_apply']
      rw [hcast] at hy
      have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n = Fin.snoc ps y := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [Fin.snoc_last, snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [Fin.snoc_castSucc, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rw [hcomp, hy]
      exact h
  rw [hbase, hstep]

/-- A selected collection of formulas with a distinguished final induction variable.
The parameter count is explicit and may vary between formulas. -/
abbrev InductionFamily := (n : Nat) → L_arith.BoundedFormula Empty (n + 1) → Prop

namespace InductionFamily

/-- Exactly the induction sentences selected by this family. -/
def theory (family : InductionFamily) : L_arith.Theory :=
  { sentence | ∃ (n : Nat) (φ : L_arith.BoundedFormula Empty (n + 1)), family n φ ∧ sentence = axInd φ }

/-- Semantic induction only for formulas belonging to the selected family. -/
def Holds (family : InductionFamily) (A : Type*) [L_arith.Structure A] : Prop :=
  ∀ n (φ : L_arith.BoundedFormula Empty (n + 1)), family n φ → ∀ ps : Fin n → A,
    φ.Realize default (Fin.snoc ps (zeroA A)) →
    (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) →
    ∀ x : A, φ.Realize default (Fin.snoc ps x)

theorem holds_of_model (family : InductionFamily) {A : Type*} [L_arith.Structure A]
    (model : A ⊨ family.theory) : family.Holds A := by
  intro n φ admitted
  apply (realize_axInd_iff φ).mp
  exact @Theory.realize_sentence_of_mem _ A _ family.theory model _ ⟨n, φ, admitted, rfl⟩

/-- Assemble exactly the selected induction sentences from their semantic laws. -/
theorem model_of_holds (family : InductionFamily) {A : Type*} [L_arith.Structure A]
    (holds : family.Holds A) : A ⊨ family.theory := by
  rw [Theory.model_iff]
  rintro _ ⟨n, φ, admitted, rfl⟩
  exact (realize_axInd_iff φ).mpr (holds n φ admitted)

theorem models_iff (family : InductionFamily) {A : Type*} [L_arith.Structure A] :
    A ⊨ family.theory ↔ family.Holds A :=
  ⟨family.holds_of_model, family.model_of_holds⟩

/-- Restrict semantic induction independently of the elementary arithmetic laws. -/
theorem Holds.restrict {P Q : InductionFamily} {A : Type*} [L_arith.Structure A]
    (holds : Q.Holds A) (included : ∀ n φ, P n φ → Q n φ) : P.Holds A :=
  fun n φ allowed => holds n φ (included n φ allowed)

end InductionFamily
end OpenTuring.Arithmetic.Model
