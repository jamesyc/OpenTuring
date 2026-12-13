/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaStep
public import OpenTuring.Theory.ZF.ORear.Internal.FreeSubstitution

/-! Relativization and interpretation of internal membership codes. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section InterpA

variable {M : Type} [PAStructure M] [PAModel M]

/-- An internal first-order interpretation of `=` and `∈` as `PAFunN 2` formula builders. -/
structure FOInterpCode (M : Type) [PAStructure M] [PAModel M] where
  EqF : PAM M → PAM M → PAM M
  MemF : PAM M → PAM M → PAM M
  paFun_eq : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ EqF (xs 0) (xs 1))
  paFun_mem : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ MemF (xs 0) (xs 1))

noncomputable def FOInterpCode.algebra (I : FOInterpCode M) : FormulaAlgebra M where
  childArg _ _ := 0
  bottom _ _ := fBotA M
  equality c _ := I.EqF (fArg1A c) (fArg2A c)
  membership c _ := I.MemF (fArg1A c) (fArg2A c)
  predicate c _ := c
  imp := fImpA
  quantify c _ := fAllA (fArg1A c)
  childArg_fun _ _ := paFun_const 0
  bottom_fun _ _ := paFun_const _
  equality_fun hc _ := paFun_apply_binary I.paFun_eq (paFun_fArg1A hc) (paFun_fArg2A hc)
  membership_fun hc _ := paFun_apply_binary I.paFun_mem (paFun_fArg1A hc) (paFun_fArg2A hc)
  predicate_fun hc _ := hc
  imp_fun hx hy := paFun_fImpA hx hy
  quantify_fun hc _ := paFun_fAllA (paFun_fArg1A hc)

noncomputable def FOInterpCode.spec (I : FOInterpCode M) : TreeRecSpec M :=
  I.algebra.toSpec

/-- Internal syntactic interpretation of an `fCode` formula under `I : FOInterpCode M`. -/
noncomputable def FOInterpCode.interpA (I : FOInterpCode M) (φ : PAM M) : PAM M :=
  I.spec.eval φ 0

theorem FOInterpCode.paFun_interpA (I : FOInterpCode M) {k : ℕ}
    {fφ : (Fin k → PAM M) → PAM M} (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ I.interpA (fφ xs)) :=
  I.spec.paFun_app hφ (paFun_const 0)

@[simp] theorem FOInterpCode.interpA_of_fTag_zero (I : FOInterpCode M) {φ : PAM M}
    (hz : fTagA φ = 0) : I.interpA φ = fBotA M :=
  I.algebra.eval_zero 0 hz

@[simp] theorem FOInterpCode.interpA_bot (I : FOInterpCode M) :
    I.interpA (fBotA M) = fBotA M :=
  I.interpA_of_fTag_zero fTagA_zero

@[simp] theorem FOInterpCode.interpA_eq (I : FOInterpCode M) (x y : PAM M) :
    I.interpA (fEqA x y) = I.EqF x y := by
  simpa only [FOInterpCode.algebra, fArg1A_eq, fArg2A_eq] using! I.algebra.eval_eq 0 x y

@[simp] theorem FOInterpCode.interpA_mem (I : FOInterpCode M) (x y : PAM M) :
    I.interpA (fMemA x y) = I.MemF x y := by
  simpa only [FOInterpCode.algebra, fArg1A_mem, fArg2A_mem] using! I.algebra.eval_mem 0 x y

@[simp] theorem FOInterpCode.interpA_pred (I : FOInterpCode M) (p xs : PAM M) :
    I.interpA (fPredA p xs) = fPredA p xs :=
  I.algebra.eval_pred 0 p xs

@[simp] theorem FOInterpCode.interpA_imp (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fImpA φ ψ) = fImpA (I.interpA φ) (I.interpA ψ) :=
  I.algebra.eval_imp 0 φ ψ

@[simp] theorem FOInterpCode.interpA_all (I : FOInterpCode M) (x φ : PAM M) :
    I.interpA (fAllA x φ) = fAllA x (I.interpA φ) := by
  simpa only [FOInterpCode.algebra, fArg1A_all] using! I.algebra.eval_all 0 x φ

@[simp] theorem FOInterpCode.interpA_neg (I : FOInterpCode M) (φ : PAM M) :
    I.interpA (fNegA φ) = fNegA (I.interpA φ) := by
  simp [fNegA]

@[simp] theorem FOInterpCode.interpA_or (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fOrA φ ψ) = fOrA (I.interpA φ) (I.interpA ψ) := by
  simp [fOrA]

@[simp] theorem FOInterpCode.interpA_and (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fAndA φ ψ) = fAndA (I.interpA φ) (I.interpA ψ) := by
  simp [fAndA]

@[simp] theorem FOInterpCode.interpA_iff (I : FOInterpCode M) (φ ψ : PAM M) :
    I.interpA (fIffA φ ψ) = fIffA (I.interpA φ) (I.interpA ψ) := by
  simp [fIffA]

@[simp] theorem FOInterpCode.interpA_ex (I : FOInterpCode M) (x φ : PAM M) :
    I.interpA (fExA x φ) = fExA x (I.interpA φ) := by
  simp [fExA]

theorem FOInterpCode.hasFreeA_interpA (I : FOInterpCode M)
    (hE : ∀ v a b : PAM M, hasFreeA v (I.EqF a b) = bOrA (bEqA v a) (bEqA v b))
    (hM : ∀ v a b : PAM M, hasFreeA v (I.MemF a b) = bOrA (bEqA v a) (bEqA v b))
    (v φ : PAM M) : hasFreeA v (I.interpA φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, hasFreeA v₀ (I.interpA φ₀) = hasFreeA v₀ φ₀) :=
    by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        hasFreeA (xs 1) (I.interpA (xs 0)) = hasFreeA (xs 1) (xs 0)) :=
      paDef_eq
        (paFun_hasFreeA (paFun_proj 1) (I.paFun_interpA (paFun_proj 0)))
        (paFun_hasFreeA (paFun_proj 1) (paFun_proj 0))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ ↦ ?_) φ v
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [I.interpA_of_fTag_zero hz, hasFreeA_bot, hasFreeA_of_fTag_zero hz]
  · rw [h, I.interpA_eq, hasFreeA_eq, hE]
  · rw [h, I.interpA_mem, hasFreeA_mem, hM]
  · rw [h, I.interpA_pred]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, I.interpA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ v₀, ih _ hlt₂ v₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, I.interpA_all, hasFreeA_all]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ v₀]

theorem ndProvA_interpCongr {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (I : FOInterpCode M) (RA : PAM M → PAM M → PAM M)
    (hRA : PAFunN 2 (fun xs : Fin 2 → PAM M ↦ RA (xs 0) (xs 1)))
    (hRA_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (RA a b) = 0)
    (hRA_refl : ∀ a : PAM M, NDProvA Ax 0 (RA a a))
    (hEq : ∀ a a' b b' : PAM M,
      NDProvA Ax 0 (fImpA (RA a a') (fImpA (RA b b') (fIffA (I.EqF a b) (I.EqF a' b')))))
    (hMem : ∀ a a' b b' : PAM M,
      NDProvA Ax 0 (fImpA (RA a a') (fImpA (RA b b') (fIffA (I.MemF a b) (I.MemF a' b')))))
    (x y φ : PAM M) (hp : noPredA φ = 1) (hff : freeForA x y φ = 1) :
    NDProvA Ax (fConsA (RA x y) 0) (fIffA (I.interpA φ) (I.interpA (substA x y φ))) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ x₀ y₀ : PAM M,
      noPredA φ₀ = 1 → freeForA x₀ y₀ φ₀ = 1 →
      NDProvA Ax (fConsA (RA x₀ y₀) 0) (fIffA (I.interpA φ₀) (I.interpA (substA x₀ y₀ φ₀)))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        noPredA (xs 0) = 1 → freeForA (xs 1) (xs 2) (xs 0) = 1 →
        NDProvA Ax (fConsA (RA (xs 1) (xs 2)) 0)
          (fIffA (I.interpA (xs 0)) (I.interpA (substA (xs 1) (xs 2) (xs 0))))) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_freeForA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))
          (paFun_const 1))
          (paDef_ndProvA hAx
            (paFun_fConsA (paFun_apply_binary hRA (paFun_proj 1) (paFun_proj 2)) (paFun_const 0))
            (paFun_fIffA (I.paFun_interpA (paFun_proj 0))
              (I.paFun_interpA (paFun_substA (paFun_proj 1) (paFun_proj 2) (paFun_proj 0))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun y₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih x₀ y₀ hpc hfc ↦ ?_) φ x y hp hff
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [substA_of_fTag_zero hz, I.interpA_of_fTag_zero hz]
    exact ndProvA_iffRefl Ax _ _
  · rw [h, substA_eq, I.interpA_eq, I.interpA_eq]
    have ha : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg1A c) (if fArg1A c = x₀ then y₀ else fArg1A c)) := by
      by_cases h1 : fArg1A c = x₀
      · rw [ite_eq_left h1, h1]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h1]; exact ndProvA_weaken_nil _ (hRA_refl _)
    have hb : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg2A c) (if fArg2A c = x₀ then y₀ else fArg2A c)) := by
      by_cases h2 : fArg2A c = x₀
      · rw [ite_eq_left h2, h2]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h2]; exact ndProvA_weaken_nil _ (hRA_refl _)
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (hEq _ _ _ _)) ha) hb
  · rw [h, substA_mem, I.interpA_mem, I.interpA_mem]
    have ha : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg1A c) (if fArg1A c = x₀ then y₀ else fArg1A c)) := by
      by_cases h1 : fArg1A c = x₀
      · rw [ite_eq_left h1, h1]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h1]; exact ndProvA_weaken_nil _ (hRA_refl _)
    have hb : NDProvA Ax (fConsA (RA x₀ y₀) 0)
        (RA (fArg2A c) (if fArg2A c = x₀ then y₀ else fArg2A c)) := by
      by_cases h2 : fArg2A c = x₀
      · rw [ite_eq_left h2, h2]; exact ndProvA_hyp (ctxMemA_head _ 0)
      · rw [ite_eq_right h2]; exact ndProvA_weaken_nil _ (hRA_refl _)
    exact ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (hMem _ _ _ _)) ha) hb
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, freeForA_imp, bAndA_eq_one_iff] at hfc
    have hp1 := (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 := (noPredA_bit (fArg2A c)).resolve_left hpc.2
    have hf1 := (freeForA_bit x₀ y₀ (fArg1A c)).resolve_left hfc.1
    have hf2 := (freeForA_bit x₀ y₀ (fArg2A c)).resolve_left hfc.2
    rw [h, substA_imp, I.interpA_imp, I.interpA_imp]
    exact ndProvA_impCongr (ih _ hlt₁ x₀ y₀ hp1 hf1) (ih _ hlt₂ x₀ y₀ hp2 hf2)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    by_cases hzx : fArg1A c = x₀
    · rw [h, substA_all, ite_eq_left hzx]
      exact ndProvA_iffRefl Ax _ _
    · rw [h, freeForA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam,
        bAndA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam,
        bNotA_ne_zero_iff_pam, bEqA_zero_iff] at hfc
      rcases hfc with hzx' | ⟨hzyf, hff2⟩
      · exact absurd hzx' hzx
      · have hff2' := (freeForA_bit x₀ y₀ (fArg2A c)).resolve_left hff2
        by_cases hzy : fArg1A c = y₀
        · have hf0 : hasFreeA x₀ (fArg2A c) = 0 := by
            rcases hzyf with hne | h0
            · exact absurd hzy hne
            · exact h0
          rw [h, substA_all, ite_eq_right hzx, substA_noop hf0]
          exact ndProvA_iffRefl Ax _ _
        · rw [h, substA_all, ite_eq_right hzx, I.interpA_all, I.interpA_all]
          refine ndProvA_allCongr ?_ (ih _ hlt₂ x₀ y₀ hpc hff2')
          rw [ctxFreshA_cons_iff]
          exact ⟨hRA_free _ _ _ hzx hzy, ctxFreshA_zero _⟩

end InterpA

end OpenTuring.Theory.ZF.ORear.Internal
