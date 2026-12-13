/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaStep
public import OpenTuring.Theory.ZF.ORear.Internal.ZFTrace
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ProofTransform

/-! Translate internal formula codes and their axiom instances to O'Rear's ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section CodeAndAxioms

variable {M : Type} [PAStructure M] [PAModel M]

/-- O'Rear falsum `¬ (0 = 0)`. -/
noncomputable def mzfBot (M : Type) [PAStructure M] [PAModel M] : PAM M :=
  mZfNot (mZfEq 0 0)

theorem mzf_bot_elim (A : PAM M) : MZFProvable (mZfImp (mzfBot M) A) :=
  mzf_mp (mzf_b3 (mZfEq (0 : PAM M) 0) A) mzf_eq00

theorem mzf_imp_bot_of_not (A : PAM M) : MZFProvable (mZfImp (mZfNot A) (mZfImp A (mzfBot M))) :=
  mzf_not_imp A (mzfBot M)

theorem mzf_not_of_imp_bot (A : PAM M) : MZFProvable (mZfImp (mZfImp A (mzfBot M)) (mZfNot A)) :=
  mzf_tr (mzf_mp (mzf_prefix (mzfBot M) (mZfNot A) A) (mzf_bot_elim (mZfNot A))) (mzf_absurd A)

theorem mzf_dne_bot (A : PAM M) :
    MZFProvable (mZfImp (mZfImp (mZfImp A (mzfBot M)) (mzfBot M)) A) :=
  mzf_tr
    (mzf_tr
      (mzf_mp (mzf_b1 (mZfNot A) (mZfImp A (mzfBot M)) (mzfBot M)) (mzf_imp_bot_of_not A))
      (mzf_not_of_imp_bot (mZfNot A)))
    (mzf_dne A)

noncomputable def toZFAlgebra (M : Type) [PAStructure M] [PAModel M] : FormulaAlgebra M where
  childArg _ _ := 0
  bottom _ _ := mzfBot M
  equality c _ := mZfEq (fArg1A c) (fArg2A c)
  membership c _ := mZfMem (fArg1A c) (fArg2A c)
  predicate _ _ := mzfBot M
  imp := mZfImp
  quantify c _ := mZfAll (fArg1A c)
  childArg_fun _ _ := paFun_const 0
  bottom_fun _ _ := paFun_const _
  equality_fun hc _ := paFun_mPair (paFun_mPair (paFun_fArg1A hc) (paFun_fArg2A hc)) (paFun_const 0)
  membership_fun hc _ := paFun_mPair (paFun_mPair (paFun_fArg1A hc) (paFun_fArg2A hc)) (paFun_const 1)
  predicate_fun _ _ := paFun_const _
  imp_fun hx hy := paFun_mPair (paFun_mPair hx hy) (paFun_const 2)
  quantify_fun hc _ hy := paFun_mPair (paFun_mPair (paFun_fArg1A hc) hy) (paFun_const 4)

noncomputable def toZFSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (toZFAlgebra M).toSpec

/-- Translate an internal `FOFormula` code into an O'Rear ZF formula code. -/
noncomputable def toZFCodeA (φ : PAM M) : PAM M :=
  (toZFSpec M).eval φ 0

theorem paFun_toZFCodeA {k : ℕ} {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ toZFCodeA (fφ xs)) :=
  (toZFSpec M).paFun_app hφ (paFun_const 0)

@[simp] theorem toZFCodeA_of_fTag_zero {φ : PAM M} (hz : fTagA φ = 0) :
    toZFCodeA φ = mzfBot M :=
  (toZFAlgebra M).eval_zero 0 hz

@[simp] theorem toZFCodeA_bot : toZFCodeA (fBotA M) = mzfBot M :=
  toZFCodeA_of_fTag_zero fTagA_zero

@[simp] theorem toZFCodeA_eq (x y : PAM M) : toZFCodeA (fEqA x y) = mZfEq x y := by
  simpa only [toZFAlgebra, fArg1A_eq, fArg2A_eq] using! (toZFAlgebra M).eval_eq 0 x y

@[simp] theorem toZFCodeA_mem (x y : PAM M) : toZFCodeA (fMemA x y) = mZfMem x y := by
  simpa only [toZFAlgebra, fArg1A_mem, fArg2A_mem] using! (toZFAlgebra M).eval_mem 0 x y

@[simp] theorem toZFCodeA_pred (i xs : PAM M) : toZFCodeA (fPredA i xs) = mzfBot M :=
  (toZFAlgebra M).eval_pred 0 i xs

@[simp] theorem toZFCodeA_imp (φ ψ : PAM M) :
    toZFCodeA (fImpA φ ψ) = mZfImp (toZFCodeA φ) (toZFCodeA ψ) :=
  (toZFAlgebra M).eval_imp 0 φ ψ

@[simp] theorem toZFCodeA_all (x φ : PAM M) :
    toZFCodeA (fAllA x φ) = mZfAll x (toZFCodeA φ) := by
  simpa only [toZFAlgebra, fArg1A_all] using! (toZFAlgebra M).eval_all 0 x φ

/-! ### `MZFIff` Equivalences and `ZFAxA` Translation -/

def MZFIff (P Q : PAM M) : Prop :=
  MZFProvable (mZfImp P Q) ∧ MZFProvable (mZfImp Q P)

theorem mzfIff_refl (P : PAM M) : MZFIff P P :=
  ⟨mzf_id P, mzf_id P⟩

theorem mzfIff_symm {P Q : PAM M} (h : MZFIff P Q) : MZFIff Q P :=
  ⟨h.2, h.1⟩

theorem mzfIff_trans {P Q R : PAM M} (h1 : MZFIff P Q) (h2 : MZFIff Q R) : MZFIff P R :=
  ⟨mzf_tr h1.1 h2.1, mzf_tr h2.2 h1.2⟩

theorem mzfIff_imp {P₁ P₂ Q₁ Q₂ : PAM M} (hP : MZFIff P₁ P₂) (hQ : MZFIff Q₁ Q₂) :
    MZFIff (mZfImp P₁ Q₁) (mZfImp P₂ Q₂) :=
  ⟨mzf_tr (mzf_mp (mzf_b1 P₂ P₁ Q₁) hP.2) (mzf_mp (mzf_prefix Q₁ Q₂ P₂) hQ.1),
   mzf_tr (mzf_mp (mzf_b1 P₁ P₂ Q₂) hP.1) (mzf_mp (mzf_prefix Q₂ Q₁ P₁) hQ.2)⟩

theorem mzfIff_all {x P₁ P₂ : PAM M} (h : MZFIff P₁ P₂) :
    MZFIff (mZfAll x P₁) (mZfAll x P₂) :=
  ⟨mzf_gen_imp x h.1, mzf_gen_imp x h.2⟩

theorem mzfIff_not {P₁ P₂ : PAM M} (h : MZFIff P₁ P₂) :
    MZFIff (mZfNot P₁) (mZfNot P₂) :=
  ⟨mzf_contrapose h.2, mzf_contrapose h.1⟩

theorem mzfIff_impBot_not (A : PAM M) : MZFIff (mZfImp A (mzfBot M)) (mZfNot A) :=
  ⟨mzf_not_of_imp_bot A, mzf_imp_bot_of_not A⟩

theorem mzfIff_toZFCodeA_neg (φ : PAM M) : MZFIff (toZFCodeA (fNegA φ)) (mZfNot (toZFCodeA φ)) := by
  simp only [fNegA, toZFCodeA_imp, toZFCodeA_bot]
  exact mzfIff_impBot_not (toZFCodeA φ)

theorem mzfIff_toZFCodeA_and (φ ψ : PAM M) :
    MZFIff (toZFCodeA (fAndA φ ψ)) (mZfAnd (toZFCodeA φ) (toZFCodeA ψ)) := by
  simp only [fAndA, fNegA, toZFCodeA_imp, toZFCodeA_bot, mZfAnd]
  exact mzfIff_trans (mzfIff_impBot_not _)
    (mzfIff_not (mzfIff_imp (mzfIff_refl _) (mzfIff_impBot_not _)))

theorem mzfIff_toZFCodeA_ex (x φ : PAM M) :
    MZFIff (toZFCodeA (fExA x φ)) (mZfEx x (toZFCodeA φ)) := by
  simp only [fExA, fNegA, toZFCodeA_imp, toZFCodeA_bot, toZFCodeA_all, mZfEx]
  exact mzfIff_trans (mzfIff_impBot_not _)
    (mzfIff_not (mzfIff_all (mzfIff_impBot_not _)))

theorem mzf_toZFCodeA_zfAxA {A : PAM M} (h : ZFAxA A) : MZFProvable (toZFCodeA A) := by
  rcases h with rfl | ⟨φ, rfl⟩ | rfl | rfl | rfl
  · have hiff : MZFIff (toZFCodeA (foAxExtA M)) (mAxExt : PAM M) := by
      simp only [foAxExtA, mAxExt, toZFCodeA_imp, toZFCodeA_all, toZFCodeA_eq]
      refine mzfIff_imp (mzfIff_all ?_) (mzfIff_refl _)
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
      simp only [toZFCodeA_imp, toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxRepA φ)) (mAxRep (toZFCodeA φ)) := by
      have hrhs : MZFIff (toZFCodeA (foAxRepRhsA φ)) (mAxRepRhs (toZFCodeA φ)) := by
        simp only [foAxRepRhsA, mAxRepRhs]
        refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
        simp only [toZFCodeA_all, toZFCodeA_mem]
        exact mzfIff_refl _
      simp only [foAxRepA, mAxRep]
      rw [toZFCodeA_imp]
      refine mzfIff_imp ?_ ?_
      · rw [toZFCodeA_all]
        refine mzfIff_all (mzfIff_trans (mzfIff_toZFCodeA_ex _ _)
          (mzfIff_not (mzfIff_all (mzfIff_not ?_))))
        simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_eq]
        exact mzfIff_refl _
      · refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _)
          (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        rw [toZFCodeA_all]
        refine mzfIff_all ?_
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
          (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
        · rw [toZFCodeA_imp, toZFCodeA_mem]
          exact mzfIff_imp (mzfIff_refl _) hrhs
        · rw [toZFCodeA_imp, toZFCodeA_mem]
          exact mzfIff_imp hrhs (mzfIff_refl _)
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toZFCodeA φ, rfl⟩)))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxPowA M)) (mAxPow : PAM M) := by
      simp only [foAxPowA, mAxPow]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxUniA M)) (mAxUni : PAM M) := by
      simp only [foAxUniA, mAxUni]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      simp only [toZFCodeA_all, toZFCodeA_imp, toZFCodeA_mem]
      refine mzfIff_all (mzfIff_imp ?_ (mzfIff_refl _))
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_
      simp only [toZFCodeA_mem]
      exact mzfIff_refl _
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
  · have hiff : MZFIff (toZFCodeA (foAxInfA M)) (mAxInf : PAM M) := by
      have hsing : MZFIff (toZFCodeA (foAxInfSingletonA M)) (mAxInfSingleton : PAM M) := by
        simp only [foAxInfSingletonA, mAxInfSingleton, toZFCodeA_all]
        refine mzfIff_all (mzfIff_trans (mzfIff_toZFCodeA_and _ _) ?_)
        simp only [toZFCodeA_imp, toZFCodeA_mem, toZFCodeA_eq]
        exact mzfIff_refl _
      simp only [foAxInfA, mAxInf]
      refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
      refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
        (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
      · simp only [toZFCodeA_mem]; exact mzfIff_refl _
      · rw [toZFCodeA_all]
        refine mzfIff_all ?_
        rw [toZFCodeA_imp]
        refine mzfIff_imp (by rw [toZFCodeA_mem]; exact mzfIff_refl _) ?_
        refine mzfIff_trans (mzfIff_toZFCodeA_ex _ _) (mzfIff_not (mzfIff_all (mzfIff_not ?_)))
        refine mzfIff_trans (mzfIff_toZFCodeA_and _ _)
          (mzfIff_not (mzfIff_imp ?_ (mzfIff_not ?_)))
        · simp only [toZFCodeA_mem]; exact mzfIff_refl _
        · exact hsing
    exact mzf_mp hiff.2 (mzf_ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))))))

end CodeAndAxioms

end OpenTuring.Theory.ZF.ORear.Internal
