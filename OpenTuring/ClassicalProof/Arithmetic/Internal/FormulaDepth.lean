/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Internal.GroupedFormulaStep
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Substitution

/-! Depth of coded formulas in a PA model. Atomic tags have depth zero;
implication takes one plus the maximum of the child depths, and a quantifier
adds one to the body depth. The defining trace and the substitution lemma
are shared by the Hilbert and O'Rear proof compilers. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaDepth

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

variable {M : Type*} [PAStructure M] [PAModel M]

def step (L : PAM M → PAM M → PAM M → Prop) (c _arg res : PAM M) : Prop :=
  (fTagA c ≤ 3 ∧ res = 0) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) 0 r₁ ∧ L (fArg2A c) 0 r₂ ∧ res = max r₁ r₂ + 1) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) 0 r₁ ∧ res = r₁ + 1)

noncomputable def algebra (M : Type*) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ _ := 0
  bottom _ _ := 0
  equality _ _ := 0
  membership _ _ := 0
  predicate _ _ := 0
  imp := fun x y ↦ max x y + 1
  quantify _ _ r := r + 1
  childArg_fun _ _ := paFun_const 0
  bottom_fun _ _ := paFun_const 0
  equality_fun _ _ := paFun_const 0
  membership_fun _ _ := paFun_const 0
  predicate_fun _ _ := paFun_const 0
  imp_fun hx hy := paFun_add (paFun_max hx hy) (paFun_const 1)
  quantify_fun _ _ hr := paFun_add hr (paFun_const 1)

noncomputable def spec (M : Type*) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (algebra M).toSpecAs step (by
    funext L c a r
    apply propext
    simp only [step, FormulaAlgebra.step, formulaStep, algebra,
      fTagA_le_three_iff, or_and_right, or_assoc])

theorem step_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : step L₁ c arg res) : step L₂ c arg res :=
  (spec M).mono (arg := arg) hm h

theorem step_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : step L₁ c arg r₁) (h2 : step L₂ c arg r₂) : r₁ = r₂ :=
  (spec M).det (arg := arg) hd h1 h2

noncomputable def eval (φ : PAM M) : PAM M :=
  (spec M).eval φ 0

theorem paFun_eval {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ eval (fφ xs)) :=
  (spec M).paFun_app hφ (paFun_const 0)

theorem eval_of_fTag_le_three {φ : PAM M} (hle : fTagA φ ≤ 3) :
    eval φ = 0 := by
  have h := (spec M).spec φ 0
  unfold eval
  rcases h with ⟨_, hr⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
  · exact hr
  · exact False.elim (pam_le3_ne4 hle ht)
  · exact False.elim (pam_le3_ne5 hle ht)

theorem eval_imp (φ ψ : PAM M) :
    eval (fImpA φ ψ) = max (eval φ) (eval ψ) + 1 := by
  simpa only [eval, spec, FormulaAlgebra.toSpecAs_eq, algebra]
    using! (algebra M).eval_imp 0 φ ψ

theorem eval_all (x φ : PAM M) :
    eval (fAllA x φ) = eval φ + 1 := by
  simpa only [eval, spec, FormulaAlgebra.toSpecAs_eq, algebra]
    using! (algebra M).eval_all 0 x φ

theorem eval_substA (x y φ : PAM M) : eval (substA x y φ) = eval φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
    eval (substA x₀ y₀ φ₀) = eval φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        eval (substA (xs 1) (xs 2) (xs 0)) = eval (xs 0)) :=
      paDef_eq (paFun_eval (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0)))
        (paFun_eval (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ ↦ ?_) φ x y
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz]
  · rw [h, substA_eq, eval_of_fTag_le_three (by simp [pam_1_le_3]),
      eval_of_fTag_le_three (by simp [pam_1_le_3])]
  · rw [h, substA_mem, eval_of_fTag_le_three (by simp [pam_2_le_3]),
      eval_of_fTag_le_three (by simp [pam_2_le_3])]
  · rw [h, substA_pred, eval_of_fTag_le_three (by simp),
      eval_of_fTag_le_three (by simp)]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_imp, eval_imp]
    conv_rhs => rw [h, eval_imp]
    rw [ih _ hlt₁ x₀ y₀, ih _ hlt₂ x₀ y₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, substA_all]
    conv_rhs => rw [h, eval_all]
    split_ifs
    · rw [eval_all]
    · rw [eval_all, ih _ hlt₂ x₀ y₀]

end OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaDepth
