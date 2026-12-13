/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Syntax
public import Mathlib.Data.Nat.Notation

@[expose] public section
namespace OpenTuring.ClassicalProof

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
abbrev PAFormula.iff (φ ψ : PAFormula) : PAFormula := .and (.imp φ ψ) (.imp ψ φ)

/-- Standard Hilbert proof system for first-order Peano Arithmetic ($\mathrm{PA}$), combining
classical first-order logic with equality, the six defining equations of $0, S, +, \times$, and the
full first-order induction schema. -/
inductive PAProvable : PAFormula → Prop where
  | mp {φ ψ : PAFormula} : PAProvable φ → PAProvable (.imp φ ψ) → PAProvable ψ
  | gen (x : ℕ) {φ : PAFormula} : PAProvable φ → PAProvable (.all x φ)
  | imp_k (φ ψ : PAFormula) : PAProvable (.imp φ (.imp ψ φ))
  | imp_s (φ ψ χ : PAFormula) :
      PAProvable (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : PAFormula) : PAProvable (.imp (.not (.not φ)) φ)
  | and_intro (φ ψ : PAFormula) : PAProvable (.imp φ (.imp ψ (.and φ ψ)))
  | and_left (φ ψ : PAFormula) : PAProvable (.imp (.and φ ψ) φ)
  | and_right (φ ψ : PAFormula) : PAProvable (.imp (.and φ ψ) ψ)
  | or_left (φ ψ : PAFormula) : PAProvable (.imp φ (.or φ ψ))
  | or_right (φ ψ : PAFormula) : PAProvable (.imp ψ (.or φ ψ))
  | or_elim (φ ψ χ : PAFormula) :
      PAProvable (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | all_imp (x : ℕ) (φ ψ : PAFormula) :
      PAProvable (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | all_vacuous (x : ℕ) (φ : PAFormula) (h : φ.hasFree x = false) :
      PAProvable (.imp φ (.all x φ))
  | all_elim (x : ℕ) (t : PATerm) (φ : PAFormula) (h : φ.freeFor x t = true) :
      PAProvable (.imp (.all x φ) (φ.subst x t))
  | ex_intro (x : ℕ) (t : PATerm) (φ : PAFormula) (h : φ.freeFor x t = true) :
      PAProvable (.imp (φ.subst x t) (.ex x φ))
  | ex_elim (x : ℕ) (φ ψ : PAFormula) (h : ψ.hasFree x = false) :
      PAProvable (.imp (.all x (.imp φ ψ)) (.imp (.ex x φ) ψ))
  | eq_refl (t : PATerm) : PAProvable (.eq t t)
  | eq_subst (x : ℕ) (s t : PATerm) (φ : PAFormula)
      (hs : φ.freeFor x s = true) (ht : φ.freeFor x t = true) :
      PAProvable (.imp (.eq s t) (.imp (φ.subst x s) (φ.subst x t)))
  | pa_zero_ne_succ : PAProvable (.not (.eq (.succ (.var 0)) .zero))
  | pa_succ_inj :
      PAProvable (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))
  | pa_add_zero : PAProvable (.eq (.add (.var 0) .zero) (.var 0))
  | pa_add_succ :
      PAProvable (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))
  | pa_mul_zero : PAProvable (.eq (.mul (.var 0) .zero) .zero)
  | pa_mul_succ :
      PAProvable (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))
  | pa_ind (x : ℕ) (φ : PAFormula) :
      PAProvable (.imp (φ.subst x .zero)
        (.imp (.all x (.imp φ (φ.subst x (.succ (.var x))))) (.all x φ)))

namespace Arithmetic

theorem freeFor_of_no_vars {x : ℕ} {s : PATerm} (hs : ∀ y, s.hasVar y = false) (φ : PAFormula) :
    φ.freeFor x s = true := by
  induction φ with
  | bot | eq _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [PAFormula.freeFor, ih₁, ih₂]
  | all y _ ih | ex y _ ih =>
    simp [PAFormula.freeFor, hs y, ih]

theorem freeFor_zero (x : ℕ) (φ : PAFormula) : φ.freeFor x .zero = true :=
  freeFor_of_no_vars (fun _ ↦ rfl) φ

theorem freeFor_ofNat (x n : ℕ) (φ : PAFormula) : φ.freeFor x (.ofNat n) = true := by
  refine freeFor_of_no_vars (fun y ↦ ?_) φ
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem freeFor_succ_self (x : ℕ) (φ : PAFormula) :
    φ.freeFor x (.succ (.var x)) = true := by
  induction φ with
  | bot | eq _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [PAFormula.freeFor, ih₁, ih₂]
  | all y φ ih | ex y φ ih =>
    simp only [PAFormula.freeFor, PATerm.hasVar]
    by_cases hxy : y = x
    · simp [hxy]
    · simp [hxy, Ne.symm hxy, ih]

/-! ## Section 3: Classical Soundness of `PAProvable` Across All `PAModel`s -/

/-- Soundness of `PAProvable` in every first-order `PAModel`. -/
theorem paProvable_sound {M : Type*} [PAStructure M] [PAModel M] {φ : PAFormula}
    (h : PAProvable φ) (v : ℕ → M) : PAFormula.HoldsIn v φ := by
  induction h generalizing v with
  | mp _ _ ihφ ihimp => exact ihimp v (ihφ v)
  | gen x _ ih => intro a; exact ih (Function.update v x a)
  | imp_k _ _ => intro h₁ _; exact h₁
  | imp_s _ _ _ => intro h₁ h₂ h₃; exact h₁ h₃ (h₂ h₃)
  | dne _ => exact Classical.not_not.mp
  | and_intro _ _ => exact And.intro
  | and_left _ _ => exact And.left
  | and_right _ _ => exact And.right
  | or_left _ _ => exact Or.inl
  | or_right _ _ => exact Or.inr
  | or_elim _ _ _ =>
    intro h₁ h₂ h₃
    exact h₃.elim h₁ h₂
  | all_imp x _ _ =>
    intro h₁ h₂ a
    exact h₁ a (h₂ a)
  | all_vacuous x φ hx =>
    intro hφ a
    exact (holdsIn_update_of_hasFree_false v a hx).mpr hφ
  | all_elim x t φ hf =>
    intro hall
    exact (holdsIn_subst v hf).mpr (hall (PATerm.evalIn v t))
  | ex_intro x t φ hf =>
    intro hsub
    exact ⟨PATerm.evalIn v t, (holdsIn_subst v hf).mp hsub⟩
  | ex_elim x φ ψ hx =>
    rintro hall ⟨a, ha⟩
    exact (holdsIn_update_of_hasFree_false v a hx).mp (hall a ha)
  | eq_refl _ => rfl
  | eq_subst x s t φ hs ht =>
    intro heq hφs
    have h1 := (holdsIn_subst v hs).mp hφs
    rw [heq] at h1
    exact (holdsIn_subst v ht).mpr h1
  | pa_zero_ne_succ => exact (inferInstance : ArithmeticLaws M).succ_ne_zero (v 0)
  | pa_succ_inj => exact (inferInstance : ArithmeticLaws M).succ_inj
  | pa_add_zero => exact (inferInstance : ArithmeticLaws M).add_zero (v 0)
  | pa_add_succ => exact (inferInstance : ArithmeticLaws M).add_succ (v 0) (v 1)
  | pa_mul_zero => exact (inferInstance : ArithmeticLaws M).mul_zero (v 0)
  | pa_mul_succ => exact (inferInstance : ArithmeticLaws M).mul_succ (v 0) (v 1)
  | pa_ind x φ =>
    intro h0 hs a
    have h0' : PAFormula.HoldsIn (Function.update v x PAStructure.zero) φ :=
      (holdsIn_subst v (freeFor_zero x φ)).mp h0
    have hs' : ∀ b : M, PAFormula.HoldsIn (Function.update v x b) φ →
        PAFormula.HoldsIn (Function.update v x (PAStructure.succ b)) φ := by
      intro b hb
      have hstep := hs b hb
      have hsub := (holdsIn_subst (Function.update v x b) (freeFor_succ_self x φ)).mp hstep
      simpa [PATerm.evalIn] using hsub
    exact FormulaInduction.ind (admitted := fun _ => True) x φ trivial v h0' hs' a

end Arithmetic

end OpenTuring.ClassicalProof
