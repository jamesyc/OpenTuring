/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Arithmetic.OperationLaws
public import OpenTuring.ClassicalProof.Arithmetic.Terms
public import Mathlib.Logic.Function.Basic

/-! Semantics of named arithmetic formulas in arbitrary first-order structures and the model
axioms for arithmetic. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic

/-! ## Section 1: $\mathcal{L}_{\mathrm{PA}}$-Structures and Models -/

/-- Interpretation of the signature $\mathcal{L}_{\mathrm{PA}} = \{0, S, +, \times\}$ on a carrier
type `M`. -/
class PAStructure (M : Type*) where
  /-- Interpretation of `0`. -/
  zero : M
  /-- Interpretation of successor $S$. -/
  succ : M → M
  /-- Interpretation of addition $+$. -/
  add : M → M → M
  /-- Interpretation of multiplication $\times$. -/
  mul : M → M → M

/-- Evaluate a `PATerm` in an $\mathcal{L}_{\mathrm{PA}}$-structure `M` under assignment `v`. -/
def PATerm.evalIn {M : Type*} [PAStructure M] (v : Nat → M) : PATerm → M
  | .var x => v x
  | .zero => PAStructure.zero
  | .succ t => PAStructure.succ (PATerm.evalIn v t)
  | .add t₁ t₂ => PAStructure.add (PATerm.evalIn v t₁) (PATerm.evalIn v t₂)
  | .mul t₁ t₂ => PAStructure.mul (PATerm.evalIn v t₁) (PATerm.evalIn v t₂)

/-- Tarski satisfaction of a `PAFormula` in an $\mathcal{L}_{\mathrm{PA}}$-structure `M` under
assignment `v`. -/
def PAFormula.HoldsIn {M : Type*} [PAStructure M] (v : Nat → M) : PAFormula → Prop
  | .bot => False
  | .eq t₁ t₂ => PATerm.evalIn v t₁ = PATerm.evalIn v t₂
  | .and φ ψ => PAFormula.HoldsIn v φ ∧ PAFormula.HoldsIn v ψ
  | .or φ ψ => PAFormula.HoldsIn v φ ∨ PAFormula.HoldsIn v ψ
  | .imp φ ψ => PAFormula.HoldsIn v φ → PAFormula.HoldsIn v ψ
  | .all x φ => ∀ a : M, PAFormula.HoldsIn (Function.update v x a) φ
  | .ex x φ => ∃ a : M, PAFormula.HoldsIn (Function.update v x a) φ

theorem PATerm.evalIn_rename {M : Type*} [PAStructure M] (σ : Nat → Nat) (u : Nat → M) (t : PATerm) :
    PATerm.evalIn u (PATerm.rename σ t) = PATerm.evalIn (u ∘ σ) t := by
  induction t with
  | var _ | zero => rfl
  | succ _ ih => exact congrArg PAStructure.succ ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

theorem PAFormula.holdsIn_rename {M : Type*} [PAStructure M] {σ : Nat → Nat} (hσ : Function.Injective σ)
    (u : Nat → M) (φ : PAFormula) :
    PAFormula.HoldsIn u (PAFormula.rename σ φ) ↔ PAFormula.HoldsIn (u ∘ σ) φ := by
  induction φ generalizing u with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.rename, PAFormula.HoldsIn, PATerm.evalIn_rename]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ u) (ih₂ u)
  | all x φ ih =>
    simp only [PAFormula.rename, PAFormula.HoldsIn]
    refine forall_congr' fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]
  | ex x φ ih =>
    simp only [PAFormula.rename, PAFormula.HoldsIn]
    refine exists_congr fun a ↦ (ih (Function.update u (σ x) a)).trans ?_
    have heq : Function.update u (σ x) a ∘ σ = Function.update (u ∘ σ) x a := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hσ.ne hzx]
    rw [heq]

/-- Successor and arithmetic recursion laws, independently of induction.
This interface intentionally does not claim to be Robinson Q: it does not
include the predecessor axiom. -/
abbrev ArithmeticLaws (M : Type*) [PAStructure M] : Prop :=
  OpenTuring.Arithmetic.OperationLaws (PAStructure.zero : M) PAStructure.succ PAStructure.add PAStructure.mul

/-- First-order induction for a caller-selected class of formulas. -/
class FormulaInduction (M : Type*) [PAStructure M] (admitted : PAFormula → Prop) : Prop where
  ind : ∀ (x : Nat) (φ : PAFormula), admitted φ → ∀ (v : Nat → M),
    PAFormula.HoldsIn (Function.update v x PAStructure.zero) φ →
    (∀ a : M, PAFormula.HoldsIn (Function.update v x a) φ →
      PAFormula.HoldsIn (Function.update v x (PAStructure.succ a)) φ) →
    ∀ a : M, PAFormula.HoldsIn (Function.update v x a) φ

/-- Full PA is the named specialization using every formula for induction. -/
class PAModel (M : Type*) [PAStructure M] : Prop extends
    OpenTuring.Arithmetic.OperationLaws (PAStructure.zero : M) PAStructure.succ PAStructure.add PAStructure.mul,
    FormulaInduction M (fun _ => True)

/-- Restrict the induction language independently of the arithmetic laws. -/
theorem FormulaInduction.restrict {M : Type*} [PAStructure M]
    {P Q : PAFormula → Prop} (induction : FormulaInduction M Q)
    (included : ∀ φ, P φ → Q φ) : FormulaInduction M P where
  ind x φ allowed := induction.ind x φ (included φ allowed)

/-! ## Section 2: Freshness, Variable Agreement, and Substitution Lemmas -/

theorem hasVar_false_of_freshVar_le {t : PATerm} {x : Nat} (h : t.freshVar ≤ x) :
    t.hasVar x = false := by
  induction t with
  | var y =>
    simp only [PATerm.freshVar] at h
    simp only [PATerm.hasVar, beq_eq_false_iff_ne]
    omega
  | zero => rfl
  | succ t ih => exact ih h
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [PATerm.freshVar, Nat.max_le] at h
    simp only [PATerm.hasVar, Bool.or_eq_false_iff]
    exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem evalIn_congr {M : Type*} [PAStructure M] {v₁ v₂ : Nat → M} {t : PATerm}
    (h : ∀ x, t.hasVar x = true → v₁ x = v₂ x) :
    PATerm.evalIn v₁ t = PATerm.evalIn v₂ t := by
  induction t with
  | var x => exact h x (by simp [PATerm.hasVar])
  | zero => rfl
  | succ t ih => exact congrArg PAStructure.succ (ih h)
  | add t₁ t₂ ih₁ ih₂ =>
    refine congrArg₂ PAStructure.add (ih₁ fun x hx ↦ h x ?_) (ih₂ fun x hx ↦ h x ?_) <;>
      simp [PATerm.hasVar, hx]
  | mul t₁ t₂ ih₁ ih₂ =>
    refine congrArg₂ PAStructure.mul (ih₁ fun x hx ↦ h x ?_) (ih₂ fun x hx ↦ h x ?_) <;>
      simp [PATerm.hasVar, hx]

theorem evalIn_update_of_hasVar_false {M : Type*} [PAStructure M] (v : Nat → M)
    {x : Nat} (a : M) {t : PATerm} (hx : t.hasVar x = false) :
    PATerm.evalIn (Function.update v x a) t = PATerm.evalIn v t := by
  refine evalIn_congr fun y hy ↦ ?_
  have hne : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
  exact Function.update_of_ne hne a v

theorem holdsIn_congr {M : Type*} [PAStructure M] {v₁ v₂ : Nat → M} {φ : PAFormula}
    (h : ∀ x, φ.hasFree x = true → v₁ x = v₂ x) :
    PAFormula.HoldsIn v₁ φ ↔ PAFormula.HoldsIn v₂ φ := by
  induction φ generalizing v₁ v₂ with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    have e₁ : PATerm.evalIn v₁ t₁ = PATerm.evalIn v₂ t₁ :=
      evalIn_congr fun x hx ↦ h x (by simp [PAFormula.hasFree, hx])
    have e₂ : PATerm.evalIn v₁ t₂ = PATerm.evalIn v₂ t₂ :=
      evalIn_congr fun x hx ↦ h x (by simp [PAFormula.hasFree, hx])
    simp only [PAFormula.HoldsIn, e₁, e₂]
  | and φ ψ ih₁ ih₂ =>
    refine and_congr (ih₁ fun x hx ↦ h x ?_) (ih₂ fun x hx ↦ h x ?_) <;>
      simp [PAFormula.hasFree, hx]
  | or φ ψ ih₁ ih₂ =>
    refine or_congr (ih₁ fun x hx ↦ h x ?_) (ih₂ fun x hx ↦ h x ?_) <;>
      simp [PAFormula.hasFree, hx]
  | imp φ ψ ih₁ ih₂ =>
    refine imp_congr (ih₁ fun x hx ↦ h x ?_) (ih₂ fun x hx ↦ h x ?_) <;>
      simp [PAFormula.hasFree, hx]
  | all y φ ih =>
    refine forall_congr' fun a ↦ ih fun x hx ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [Function.update_of_ne hxy]
      exact h x (by simp [PAFormula.hasFree, Ne.symm hxy, hx])
  | ex y φ ih =>
    refine exists_congr fun a ↦ ih fun x hx ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [Function.update_of_ne hxy]
      exact h x (by simp [PAFormula.hasFree, Ne.symm hxy, hx])

theorem holdsIn_update_of_hasFree_false {M : Type*} [PAStructure M] (v : Nat → M)
    {x : Nat} (a : M) {φ : PAFormula} (hx : φ.hasFree x = false) :
    PAFormula.HoldsIn (Function.update v x a) φ ↔ PAFormula.HoldsIn v φ := by
  refine holdsIn_congr fun y hy ↦ ?_
  have hne : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
  exact Function.update_of_ne hne a v

theorem evalIn_subst {M : Type*} [PAStructure M] (v : Nat → M) (x : Nat) (s t : PATerm) :
    PATerm.evalIn v (t.subst x s) = PATerm.evalIn (Function.update v x (PATerm.evalIn v s)) t := by
  induction t with
  | var y =>
    simp only [PATerm.subst]
    by_cases hxy : y = x
    · subst hxy; simp [PATerm.evalIn]
    · simp [hxy, PATerm.evalIn]
  | zero => rfl
  | succ t ih => exact congrArg PAStructure.succ ih
  | add t₁ t₂ ih₁ ih₂ => exact congrArg₂ PAStructure.add ih₁ ih₂
  | mul t₁ t₂ ih₁ ih₂ => exact congrArg₂ PAStructure.mul ih₁ ih₂

theorem subst_eq_self_of_hasFree_false {φ : PAFormula} {x : Nat} (s : PATerm)
    (hx : φ.hasFree x = false) : φ.subst x s = φ := by
  have term_eq : ∀ {t : PATerm}, t.hasVar x = false → t.subst x s = t := by
    intro t ht
    induction t with
    | var y =>
      simp only [PATerm.hasVar, beq_eq_false_iff_ne] at ht
      simp [PATerm.subst, ht]
    | zero => rfl
    | succ t ih => exact congrArg PATerm.succ (ih ht)
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [PATerm.hasVar, Bool.or_eq_false_iff] at ht
      exact congrArg₂ PATerm.add (ih₁ ht.1) (ih₂ ht.2)
    | mul t₁ t₂ ih₁ ih₂ =>
      simp only [PATerm.hasVar, Bool.or_eq_false_iff] at ht
      exact congrArg₂ PATerm.mul (ih₁ ht.1) (ih₂ ht.2)
  induction φ with
  | bot => rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.hasFree, Bool.or_eq_false_iff] at hx
    exact congrArg₂ PAFormula.eq (term_eq hx.1) (term_eq hx.2)
  | and φ ψ ih₁ ih₂ =>
    simp only [PAFormula.hasFree, Bool.or_eq_false_iff] at hx
    exact congrArg₂ PAFormula.and (ih₁ hx.1) (ih₂ hx.2)
  | or φ ψ ih₁ ih₂ =>
    simp only [PAFormula.hasFree, Bool.or_eq_false_iff] at hx
    exact congrArg₂ PAFormula.or (ih₁ hx.1) (ih₂ hx.2)
  | imp φ ψ ih₁ ih₂ =>
    simp only [PAFormula.hasFree, Bool.or_eq_false_iff] at hx
    exact congrArg₂ PAFormula.imp (ih₁ hx.1) (ih₂ hx.2)
  | all y φ ih =>
    simp only [PAFormula.subst]
    by_cases hxy : y = x
    · simp [hxy]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [PAFormula.hasFree, hb, Bool.not_false, Bool.true_and] at hx
      simp [hb, ih hx]
  | ex y φ ih =>
    simp only [PAFormula.subst]
    by_cases hxy : y = x
    · simp [hxy]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [PAFormula.hasFree, hb, Bool.not_false, Bool.true_and] at hx
      simp [hb, ih hx]

theorem holdsIn_subst {M : Type*} [PAStructure M] (v : Nat → M) {x : Nat} {s : PATerm} {φ : PAFormula}
    (hf : φ.freeFor x s = true) :
    PAFormula.HoldsIn v (φ.subst x s) ↔
      PAFormula.HoldsIn (Function.update v x (PATerm.evalIn v s)) φ := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | eq t₁ t₂ => simp only [PAFormula.subst, PAFormula.HoldsIn, evalIn_subst]
  | and φ ψ ih₁ ih₂ =>
    simp only [PAFormula.freeFor, Bool.and_eq_true] at hf
    exact and_congr (ih₁ v hf.1) (ih₂ v hf.2)
  | or φ ψ ih₁ ih₂ =>
    simp only [PAFormula.freeFor, Bool.and_eq_true] at hf
    exact or_congr (ih₁ v hf.1) (ih₂ v hf.2)
  | imp φ ψ ih₁ ih₂ =>
    simp only [PAFormula.freeFor, Bool.and_eq_true] at hf
    exact imp_congr (ih₁ v hf.1) (ih₂ v hf.2)
  | all y φ ih =>
    simp only [PAFormula.subst]
    by_cases hxy : y = x
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, PAFormula.HoldsIn]
      refine forall_congr' fun a ↦ ?_
      rw [Function.update_idem]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte, PAFormula.HoldsIn]
      simp only [PAFormula.freeFor, hb, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hf
      rcases hf with ⟨hno | hsy, hf'⟩
      · refine forall_congr' fun a ↦ ?_
        rw [subst_eq_self_of_hasFree_false s hno, Function.update_comm (Ne.symm hxy),
          holdsIn_update_of_hasFree_false _ _ hno]
      · refine forall_congr' fun a ↦ ?_
        rw [ih (Function.update v y a) hf', evalIn_update_of_hasVar_false v a hsy,
          Function.update_comm hxy]
  | ex y φ ih =>
    simp only [PAFormula.subst]
    by_cases hxy : y = x
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, PAFormula.HoldsIn]
      refine exists_congr fun a ↦ ?_
      rw [Function.update_idem]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte, PAFormula.HoldsIn]
      simp only [PAFormula.freeFor, hb, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hf
      rcases hf with ⟨hno | hsy, hf'⟩
      · refine exists_congr fun a ↦ ?_
        rw [subst_eq_self_of_hasFree_false s hno, Function.update_comm (Ne.symm hxy),
          holdsIn_update_of_hasFree_false _ _ hno]
      · refine exists_congr fun a ↦ ?_
        rw [ih (Function.update v y a) hf', evalIn_update_of_hasVar_false v a hsy,
          Function.update_comm hxy]

end OpenTuring.ClassicalProof.Arithmetic

namespace OpenTuring.ClassicalProof

/-- Smallest variable index strictly greater than every variable (free or bound) occurring in a
`PAFormula`. -/
def PAFormula.maxVar : PAFormula → Nat
  | .bot => 0
  | .eq t₁ t₂ => max t₁.freshVar t₂.freshVar
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.maxVar ψ.maxVar
  | .all x φ | .ex x φ => max (x + 1) φ.maxVar

end OpenTuring.ClassicalProof
