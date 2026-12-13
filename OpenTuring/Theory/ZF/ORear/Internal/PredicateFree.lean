/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.AxiomRenaming
public import OpenTuring.Theory.ZF.ORear.Internal.Interpretation
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Hilbert
public import OpenTuring.Theory.ZF.ORear.Internal.LiftDeduction
public import OpenTuring.Theory.ZF.ORear.FromZF.Result

/-! Predicate-free proofs and invariance under block renaming. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Theory.ZF.ORear.Internal.Hull
open OpenTuring.Arithmetic.Model

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

section CGB2Bridge

variable {M : Type} [PAStructure M] [PAModel M]

private theorem usesVarA_or (v φ ψ : PAM M) :
    usesVarA v (fOrA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp [fOrA, usesVarA_imp, usesVarA_neg]

private theorem usesVarA_and (v φ ψ : PAM M) :
    usesVarA v (fAndA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp [fAndA, usesVarA_neg, usesVarA_imp]

private theorem usesVarA_iff (v φ ψ : PAM M) :
    usesVarA v (fIffA φ ψ) = bOrA (usesVarA v φ) (usesVarA v ψ) := by
  simp only [fIffA, usesVarA_and, usesVarA_imp]
  rcases usesVarA_bit v φ with h | h <;> rcases usesVarA_bit v ψ with k | k <;>
    simp [h, k, bOrA, one_ne_zero_pam]

private theorem usesVarA_ex (v x φ : PAM M) :
    usesVarA v (fExA x φ) = bOrA (bEqA v x) (usesVarA v φ) := by
  simp [fExA, usesVarA_neg, usesVarA_all]

theorem hasBoundA_or (v φ ψ : PAM M) :
    hasBoundA v (fOrA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp [fOrA, hasBoundA_imp, hasBoundA_neg]

theorem hasBoundA_and (v φ ψ : PAM M) :
    hasBoundA v (fAndA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp [fAndA, hasBoundA_neg, hasBoundA_imp]

theorem hasBoundA_iff (v φ ψ : PAM M) :
    hasBoundA v (fIffA φ ψ) = bOrA (hasBoundA v φ) (hasBoundA v ψ) := by
  simp only [fIffA, hasBoundA_and, hasBoundA_imp]
  rcases hasBoundA_bit v φ with h | h <;> rcases hasBoundA_bit v ψ with k | k <;>
    simp [h, k, bOrA, one_ne_zero_pam]

theorem hasBoundA_ex (v x φ : PAM M) :
    hasBoundA v (fExA x φ) = bOrA (bEqA v x) (hasBoundA v φ) := by
  simp [fExA, hasBoundA_neg, hasBoundA_all]

theorem substA_or (u v φ ψ : PAM M) :
    substA u v (fOrA φ ψ) = fOrA (substA u v φ) (substA u v ψ) := by
  simp [fOrA, substA_imp, substA_neg]

theorem substA_ex_ite (u v x φ : PAM M) :
    substA u v (fExA x φ) = fExA x (if x = u then φ else substA u v φ) := by
  simp only [fExA, substA_neg, substA_all]
  split_ifs <;> rfl

theorem renameA_or (r φ ψ : PAM M) :
    renameA r (fOrA φ ψ) = fOrA (renameA r φ) (renameA r ψ) := by
  simp [fOrA, renameA_imp, renameA_neg]

theorem freshVarA_neg (φ : PAM M) : freshVarA (fNegA φ) = freshVarA φ := by
  simp only [fNegA, freshVarA_imp, freshVarA_bot]
  exact max_eq_left (zero_le_pam _)

private theorem freshVarA_or (φ ψ : PAM M) :
    freshVarA (fOrA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fOrA, freshVarA_imp, freshVarA_neg]

theorem freshVarA_and (φ ψ : PAM M) :
    freshVarA (fAndA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fAndA, freshVarA_neg, freshVarA_imp]

private theorem freshVarA_iff (φ ψ : PAM M) :
    freshVarA (fIffA φ ψ) = max (freshVarA φ) (freshVarA ψ) := by
  simp [fIffA, freshVarA_and, freshVarA_imp, max_comm]

theorem freshVarA_ex (x φ : PAM M) :
    freshVarA (fExA x φ) = max (x + 1) (freshVarA φ) := by
  simp [fExA, freshVarA_neg, freshVarA_all]

private theorem pairC_natCast (a b : ℕ) :
    pairC (PAM M) (a : PAM M) (b : PAM M) =
      ((OpenTuring.Encoding.Pairing.Cantor.pair a b : ℕ) : PAM M) := by
  rw [pairC_pam_eq, mPair_natCast, cantorPair_eq]

private theorem cFA_natCast :
    cFA (PAM M) = ((OpenTuring.ClassicalProof.Named.cF : ℕ) : PAM M) := by
  simp [cFA, ofNatA_pam]

private theorem cIA_natCast (a b : ℕ) :
    cIA (PAM M) (a : PAM M) (b : PAM M) = ((OpenTuring.ClassicalProof.Named.cI a b : ℕ) : PAM M) := by
  simp [cIA, pairC_natCast, ofNatA_pam, OpenTuring.ClassicalProof.Named.cI]

private theorem cMA_natCast (a b : ℕ) :
    cMA (PAM M) (a : PAM M) (b : PAM M) = ((OpenTuring.ClassicalProof.Named.cM a b : ℕ) : PAM M) := by
  simp [cMA, pairC_natCast, ofNatA_pam, OpenTuring.ClassicalProof.Named.cM]

private theorem cQA_natCast (x a : ℕ) :
    cQA (PAM M) (x : PAM M) (a : PAM M) = ((OpenTuring.ClassicalProof.Named.cQ x a : ℕ) : PAM M) := by
  simp [cQA, pairC_natCast, ofNatA_pam, OpenTuring.ClassicalProof.Named.cQ]

theorem max_natCast (a b : ℕ) :
    max (a : PAM M) (b : PAM M) = ((max a b : ℕ) : PAM M) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (natCast_le_iff.mpr h), max_eq_right h]
  · rw [max_eq_left (natCast_le_iff.mpr h), max_eq_left h]

theorem toCGB2A_foFormulaToA :
    ∀ φ : FOFormula, toCGB2A (foFormulaToA φ : PAM M) = (toCGB2 φ : PAM M)
  | .bot => by simp [foFormulaToA, toCGB2, cFA_natCast]
  | .eq x y => by
    simp only [foFormulaToA, toCGB2A_eq, toCGB2, cEqMA, cEqM, cEqMuA, cEqMu, cIffA, cIff, cAndA,
      cAnd,
      cMtA, cMt, max_natCast]
    rw [show ((max x y : ℕ) : PAM M) + 1 = ((max x y + 1 : ℕ) : PAM M) by push_cast; rfl]
    simp only [cMA_natCast, cIA_natCast, cQA_natCast, cFA_natCast]
  | .mem x y => by
    simp only [foFormulaToA, toCGB2A_mem, toCGB2, cMemA, cMem, cMemWA, cMemW, cEqMuA, cEqMu, cIffA,
      cIff,
      cAndA, cAnd, cMtA, cMt, max_natCast]
    rw [show ((max x y : ℕ) : PAM M) + 1 = ((max x y + 1 : ℕ) : PAM M) by push_cast; rfl,
      show ((max x y : ℕ) : PAM M) + 2 = ((max x y + 2 : ℕ) : PAM M) by push_cast; rfl]
    simp only [cMA_natCast, cIA_natCast, cQA_natCast, cFA_natCast]
  | .imp φ ψ => by
    simp [foFormulaToA, toCGB2, toCGB2A_foFormulaToA φ, toCGB2A_foFormulaToA ψ, cIA_natCast]
  | .all x φ => by
    simp [foFormulaToA, toCGB2, toCGB2A_foFormulaToA φ, cQA_natCast]

private theorem foHullBA_foFormulaToA (φ : FOFormula) (c d : ℕ) :
    foHullBA (foFormulaToA φ : PAM M) (c : PAM M) (d : PAM M) = foFormulaToA (foHullB φ c d) := by
  simp [foHullBA, foHullB, foFormulaToA, fNegA]

private theorem foHullPA_foFormulaToA (φ : FOFormula) (c d h : ℕ) :
    foHullPA (foFormulaToA φ : PAM M) (c : PAM M) (d : PAM M) (h : PAM M) =
      foFormulaToA (foHullP φ c d h) := by
  simp [foHullPA, foHullSA, foSubA, foHullBA, foHullP, foHullS, foSub, foHullB, foFormulaToA, fNegA]

theorem noPredA_foFormulaToA : ∀ φ : FOFormula, noPredA (foFormulaToA φ : PAM M) = 1
  | .bot => noPredA_bot
  | .eq _ _ => noPredA_eq _ _
  | .mem _ _ => noPredA_mem _ _
  | .imp φ ψ => by
    simp [foFormulaToA, noPredA_imp, noPredA_foFormulaToA φ, noPredA_foFormulaToA ψ,
      bAndA, one_ne_zero_pam]
  | .all _ φ => by simp [foFormulaToA, noPredA_all, noPredA_foFormulaToA φ]

/-- Predicate-free restriction of `CGB2AxA` (closed under `(R)` via `ndProvA_gb2_hull`). -/
def CGB2AxNoPredA (ψ : PAM M) : Prop :=
  (∃ φ d h : PAM M, noPredA φ = 1 ∧ toCGB2A φ ≠ d ∧ toCGB2A φ ≠ h ∧
    ψ = fExA (toCGB2A φ) (fAndA (foHullPA φ (toCGB2A φ) d h) (foHullBA φ (toCGB2A φ) d)))

theorem paDef_cgb2AxNoPredA : PADef1 (fun ψ : PAM M ↦ CGB2AxNoPredA ψ) := by
  have pψ := paFun_proj (M := M) (0 : Fin 4)
  have pφ := paFun_proj (M := M) (Fin.last 1).castSucc.castSucc
  have pd := paFun_proj (M := M) (Fin.last 2).castSucc
  have ph := paFun_proj (M := M) (Fin.last 3)
  have ha := paFun_toCGB2A pφ
  have hbdy : PADefN 4 (fun zs : Fin 4 → PAM M ↦
      noPredA (zs (Fin.last 1).castSucc.castSucc) = 1 ∧
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 2).castSucc ∧
      toCGB2A (zs (Fin.last 1).castSucc.castSucc) ≠ zs (Fin.last 3) ∧
      zs 0 = fExA (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
        (fAndA (foHullPA (zs (Fin.last 1).castSucc.castSucc)
          (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc) (zs (Fin.last 3)))
               (foHullBA (zs (Fin.last 1).castSucc.castSucc)
                 (toCGB2A (zs (Fin.last 1).castSucc.castSucc))
                  (zs (Fin.last 2).castSucc)))) :=
    paDef_and (paDef_eq (paFun_noPredA pφ) (paFun_const 1))
      (paDef_and (paDef_not (paDef_eq ha pd)) (paDef_and (paDef_not (paDef_eq ha ph))
        (paDef_eq pψ (paFun_fExA ha (paFun_fAndA (paFun_foHullPA pφ ha pd ph)
          (paFun_foHullBA pφ ha pd))))))
  have h2 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
      ∃ φ d h : PAM M, noPredA φ = 1 ∧ toCGB2A φ ≠ d ∧ toCGB2A φ ≠ h ∧
        xs 0 = fExA (toCGB2A φ) (fAndA (foHullPA φ (toCGB2A φ) d h) (foHullBA φ (toCGB2A φ) d))) :=
          by
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl
  exact h2

theorem cgb2AxNoPredA_to_cgb2AxA {ψ : PAM M} (h : CGB2AxNoPredA ψ) : CGB2AxA ψ := by
  rcases h with ⟨φ, d, h, _, hd, hh, hp⟩
  exact ⟨φ, d, h, hd, hh, hp⟩

theorem cgb2Ax_to_cgb2AxNoPredA :
    ∀ ψ : FOFormula, CGB2Ax ψ → CGB2AxNoPredA (M := M) (foFormulaToA ψ)
  | _, .hullRaw φ d h had hah => by
    refine ⟨foFormulaToA φ, (d : PAM M), (h : PAM M), noPredA_foFormulaToA φ, ?_, ?_, ?_⟩
    · rw [toCGB2A_foFormulaToA]; exact fun e ↦ had (natCast_inj_pam.mp e)
    · rw [toCGB2A_foFormulaToA]; exact fun e ↦ hah (natCast_inj_pam.mp e)
    · simp only [foFormulaToA,
        fExA, fAndA, fNegA, toCGB2A_foFormulaToA, foHullPA_foFormulaToA, foHullBA_foFormulaToA]

theorem nd_cgb2_to_ndProvA {Γ₀ : List FOFormula} {φ₀ : FOFormula} (d : ND CGB2Ax Γ₀ φ₀) :
    NDProvA (CGB2AxNoPredA (M := M)) (ctxToA Γ₀) (foFormulaToA φ₀) :=
  nd_to_ndProvA cgb2Ax_to_cgb2AxNoPredA d

theorem noPredA_renameA {rArg φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (renameA rArg φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ r₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (renameA r₀ φ₀) = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (renameA (xs 1) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_renameA (paFun_proj 1) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun r₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih r₀ hpc ↦ ?_) φ rArg hp
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [renameA_of_fTag_zero hz]; exact noPredA_of_fTag_le_two (Or.inl hz)
  · rw [h, renameA_eq, noPredA_eq]
  · rw [h, renameA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, renameA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact
      ⟨by rw [ih _ hlt₁ r₀ ((noPredA_bit (fArg1A c)).resolve_left hpc.1)]; exact one_ne_zero_pam,
       by
         rw [ih _ hlt₂ r₀ ((noPredA_bit (fArg2A c)).resolve_left hpc.2)]
         exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, renameA_all, noPredA_all]
    exact ih _ hlt₂ r₀ hpc

theorem noPredA_freshAlphaA {B φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (freshAlphaA B φ) = 1 := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ B₀ : PAM M, noPredA φ₀ = 1 →
      noPredA (freshAlphaA B₀ φ₀) = 1) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → noPredA (freshAlphaA (xs 1) (xs 0)) = 1) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_eq (paFun_noPredA (paFun_freshAlphaA (paFun_proj 1) (paFun_proj 0))) (paFun_const 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih B₀ hpc ↦ ?_) φ B hp
  rcases fCasesA c with hz | h | h | h | h | h
  · have hfa : freshAlphaA B₀ c = c := by
      simp [freshAlphaA, renameBindersA_of_fTag_le_three (Or.inl hz), mUnpair_mPair]
    rw [hfa]; exact noPredA_of_fTag_le_two (Or.inl hz)
  · rw [h, freshAlphaA_eq, noPredA_eq]
  · rw [h, freshAlphaA_mem, noPredA_mem]
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, freshAlphaA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact
      ⟨by rw [ih _ hlt₁ B₀ ((noPredA_bit (fArg1A c)).resolve_left hpc.1)]; exact one_ne_zero_pam,
           by rw [ih _ hlt₂ _ ((noPredA_bit (fArg2A c)).resolve_left hpc.2)]; exact one_ne_zero_pam⟩
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, freshAlphaA_all, noPredA_all]
    exact noPredA_substA (ih _ hlt₂ B₀ hpc)

theorem lt_toCGB2A_of_usesVarA {v φ : PAM M} (hp : noPredA φ = 1) (hu : usesVarA v φ = 1) :
    v < toCGB2A φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, noPredA φ₀ = 1 →
      usesVarA v₀ φ₀ = 1 → v₀ < toCGB2A φ₀) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        noPredA (xs 0) = 1 → usesVarA (xs 1) (xs 0) = 1 → xs 1 < toCGB2A (xs 0)) :=
      paDef_imp (paDef_eq (paFun_noPredA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
          (paDef_lt (paFun_proj 1) (paFun_toCGB2A (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih v₀ hpc huc ↦ ?_) φ v hp hu
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [usesVarA_of_fTag_zero hz] at huc; exact absurd huc zero_ne_one_pam
  · rw [h, usesVarA_eq, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_eq]
    rcases huc with rfl | rfl
    · exact lt_cEqMA_left _ _
    · exact lt_cEqMA_right _ _
  · rw [h, usesVarA_mem, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_mem]
    rcases huc with rfl | rfl
    · exact lt_cMemA_left (fArg1A c) (fArg2A c)
    · exact lt_cMemA_right (fArg1A c) (fArg2A c)
  · rw [h, noPredA_pred] at hpc; exact absurd hpc zero_ne_one_pam
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_imp, bAndA_eq_one_iff] at hpc
    rw [h, usesVarA_imp, bOrA_eq_one_iff] at huc
    rw [h, toCGB2A_imp]
    have hp1 : noPredA (fArg1A c) = 1 := by
      exact (noPredA_bit (fArg1A c)).resolve_left hpc.1
    have hp2 : noPredA (fArg2A c) = 1 := by
      exact (noPredA_bit (fArg2A c)).resolve_left hpc.2
    rcases huc with hu1 | hu2
    · have hu1' : usesVarA v₀ (fArg1A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg1A c)).resolve_left hu1
      exact lt_of_lt_of_le (ih _ hlt₁ v₀ hp1 hu1') (left_le_cIP _ _)
    · have hu2' : usesVarA v₀ (fArg2A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg2A c)).resolve_left hu2
      exact lt_of_lt_of_le (ih _ hlt₂ v₀ hp2 hu2') (right_le_cIP _ _)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, noPredA_all] at hpc
    rw [h, usesVarA_all, bOrA_eq_one_iff, bEqA_ne_zero_iff_pam] at huc
    rw [h, toCGB2A_all]
    rcases huc with rfl | hu2
    · exact right_lt_cQP (fArg1A c) (toCGB2A (fArg2A c))
    · have hu2' : usesVarA v₀ (fArg2A c) = 1 := by
        exact (usesVarA_bit v₀ (fArg2A c)).resolve_left hu2
      exact lt_trans (ih _ hlt₂ v₀ hpc hu2') (body_lt_cQP (fArg1A c) (toCGB2A (fArg2A c)))

private theorem usesVarA_toCGB2A_eq_zero {φ : PAM M} (hp : noPredA φ = 1) :
    usesVarA (toCGB2A φ) φ = 0 := by
  rcases usesVarA_bit (toCGB2A φ) φ with h0 | h1
  · exact h0
  · exact absurd (lt_toCGB2A_of_usesVarA hp h1) (lt_irrefl _)

theorem ndProvA_exCongr {Ax : PAM M → Prop} {Γ x φ₁ φ₂ : PAM M}
    (hfr : CtxFreshA x Γ) (hφ : NDProvA Ax Γ (fIffA φ₁ φ₂)) :
    NDProvA Ax Γ (fIffA (fExA x φ₁) (fExA x φ₂)) :=
  ndProvA_negCongr (ndProvA_allCongr hfr (ndProvA_negCongr hφ))

private theorem ndProvA_orCongr {Ax : PAM M → Prop} {Γ φ₁ φ₂ ψ₁ ψ₂ : PAM M}
    (h1 : NDProvA Ax Γ (fIffA φ₁ φ₂)) (h2 : NDProvA Ax Γ (fIffA ψ₁ ψ₂)) :
    NDProvA Ax Γ (fIffA (fOrA φ₁ ψ₁) (fOrA φ₂ ψ₂)) :=
  ndProvA_impCongr (ndProvA_negCongr h1) h2

private theorem foSubA_alpha (c s d h : PAM M) (hs : s ≠ c) (hsd : s ≠ d) (hsh : s ≠ h)
    (hcd : c ≠ d) (hch : c ≠ h) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA c d h) (foSubA s d h)) := by
  have hren := ndProvA_alphaRename (Ax := CGB2AxNoPredA (M := M)) 0 c s
    (fImpA (fMemA c h) (fMemA c d))
    (by simp [hasBoundA_imp, bOrA])
    (by simp [hasBoundA_imp, bOrA])
    (by simp [usesVarA_imp, usesVarA_mem, bOrA, bEqA, hs, hsh, hsd])
  have hsub : substA c s (fImpA (fMemA c h) (fMemA c d)) = fImpA (fMemA s h) (fMemA s d) := by
    simp [substA_imp, substA_mem, hch.symm, hcd.symm]
  simpa only [foSubA, hsub] using hren

/-- Ergonomic `G_B2` hull inside `NDProvA CGB2AxNoPredA` for any predicate-free `φ : PAM M`. -/
theorem ndProvA_gb2_hull {Γ : PAM M} (φ c d h : PAM M) (hp : noPredA φ = 1)
    (hφc : usesVarA c φ = 0) (hcd : c ≠ d) (hch : c ≠ h) :
    NDProvA (CGB2AxNoPredA (M := M)) Γ (fExA c (fAndA (foHullPA φ c d h) (foHullBA φ c d))) := by
  let φ₁ : PAM M := fImpA (fImpA (fMemA d h) (fMemA d h)) φ
  let a : PAM M := toCGB2A φ₁
  have hp₁ : noPredA φ₁ = 1 := by
    simp [φ₁, noPredA_imp, hp, bAndA, one_ne_zero_pam]
  have ha_gt_d : d < a := by
    have hm : d < cMemA d h := lt_cMemA_left d h
    have hi1 : cMemA d h ≤ cIA (PAM M) (cMemA d h) (cMemA d h) := left_le_cIP _ _
    have hi2 : cIA (PAM M) (cMemA d h) (cMemA d h) ≤ a := by
      simpa only [a, φ₁, toCGB2A_imp, toCGB2A_mem] using left_le_cIP _ (toCGB2A φ)
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hi1) hi2
  have ha_gt_h : h < a := by
    have hm : h < cMemA d h := lt_cMemA_right d h
    have hi1 : cMemA d h ≤ cIA (PAM M) (cMemA d h) (cMemA d h) := left_le_cIP _ _
    have hi2 : cIA (PAM M) (cMemA d h) (cMemA d h) ≤ a := by
      simpa only [a, φ₁, toCGB2A_imp, toCGB2A_mem] using left_le_cIP _ (toCGB2A φ)
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hi1) hi2
  have had : a ≠ d := ne_of_gt ha_gt_d
  have hah : a ≠ h := ne_of_gt ha_gt_h
  let s : PAM M := max (max a (max c d)) (max h (freshVarA φ)) + 1
  have hraw : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fExA a (fAndA (foHullPA φ₁ a d h) (foHullBA φ₁ a d))) :=
    ndProvA_ax 0 ⟨φ₁, d, h, hp₁, had, hah, rfl⟩
  have hφ_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA φ₁ φ) :=
    ndProvA_iffI
      (ndProvA_impI (ndProvA_impE (ndProvA_hyp (ctxMemA_head _ 0))
        (ndProvA_id _ _ (fMemA d h))))
      (ndProvA_impI (ndProvA_impI (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ 0)))))
  have ha_not_φ : usesVarA a φ = 0 := by
    have h1 := usesVarA_toCGB2A_eq_zero hp₁
    change usesVarA a φ₁ = 0 at h1
    rw [show φ₁ = fImpA (fImpA (fMemA d h) (fMemA d h)) φ from rfl,
      usesVarA_imp, bOrA_zero_iff] at h1
    exact h1.2
  have hB_iff : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullBA φ₁ a d) (foHullBA φ a d)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hφ_iff (ndProvA_negCongr
      (ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hφ_iff (ndProvA_iffRefl _ 0 _)))))
  have hsa : s ≠ a := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _))
  have hsc : s ≠ c := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
      (lt_succ_self_pam _))
  have hsd : s ≠ d := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (lt_succ_self_pam _))
  have hsh : s ≠ h := ne_of_gt (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hsφ : usesVarA s φ = 0 := usesVarA_eq_zero_of_ge (le_of_lt (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)))
  have hSub_a_s : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA a d h) (foSubA s d h)) :=
    foSubA_alpha a s d h hsa hsd hsh had hah
  let S_mid : PAM M → PAM M := fun x ↦ fAllA h (fImpA (foSubA s d h) (foHullBA φ x d))
  let P_mid : PAM M → PAM M :=
    fun x ↦ fAllA d (fImpA (fAllA h (fImpA (S_mid x) (fNegA φ))) (fNegA (fMemA d x)))
  have hS1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullSA φ₁ a d h) (S_mid a)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hSub_a_s hB_iff)
  have hP1 : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foHullPA φ₁ a d h) (P_mid a)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hS1 (ndProvA_negCongr hφ_iff)))
      (ndProvA_iffRefl _ 0 _))
  have hAnd1 : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAndA (foHullPA φ₁ a d h) (foHullBA φ₁ a d)) (fAndA (P_mid a) (foHullBA φ a d))) :=
    ndProvA_andCongr hP1 hB_iff
  have hex_mid_a : NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA a (fAndA (P_mid a) (foHullBA φ a d))) :=
    ndProvA_impE (ndProvA_iffE1 (ndProvA_exCongr (ctxFreshA_zero a) hAnd1)) hraw
  have hsubst_body : substA a c (fAndA (P_mid a) (foHullBA φ a d)) =
      fAndA (P_mid c) (foHullBA φ c d) := by
    have hns : substA a c φ = φ := substA_noop (hasFreeA_eq_zero_of_usesVarA ha_not_φ)
    simp only [substA_and, P_mid, S_mid, foHullBA, foSubA, substA_all, substA_imp, substA_neg,
      substA_mem, had.symm, hah.symm, hsa, ↓reduceIte, hns]
  have hba : hasBoundA a (fAndA (P_mid a) (foHullBA φ a d)) = 0 := by
    have hbφ : hasBoundA a φ = 0 := hasBoundA_eq_zero_of_usesVarA ha_not_φ
    simp [hasBoundA_and, P_mid, S_mid, foHullBA, foSubA, hasBoundA_all, hasBoundA_imp,
      hasBoundA_neg, had, hah, hsa.symm, hbφ, bOrA, bEqA]
  have hex_mid_c : NDProvA (CGB2AxNoPredA (M := M)) 0 (fExA c (fAndA (P_mid c) (foHullBA φ c d))) :=
    by
    by_cases hac : a = c
    · subst hac; exact hex_mid_a
    · have huc' : usesVarA c (fAndA (P_mid a) (foHullBA φ a d)) = 0 := by
        simp [usesVarA_and, P_mid, S_mid, foHullBA, foSubA, usesVarA_all, usesVarA_imp,
          usesVarA_neg, usesVarA_mem, hcd, hch, hsc.symm, Ne.symm hac, hφc, bOrA, bEqA]
      have hbc : hasBoundA c (fAndA (P_mid a) (foHullBA φ a d)) = 0 :=
        hasBoundA_eq_zero_of_usesVarA huc'
      have hren := ndProvA_exAlpha (Ax := CGB2AxNoPredA (M := M)) 0 a c
        (fAndA (P_mid a) (foHullBA φ a d)) hba hbc huc'
      have hstep := ndProvA_impE (ndProvA_iffE1 hren) hex_mid_a
      rwa [hsubst_body] at hstep
  have hSub_s_c : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (foSubA s d h) (foSubA c d h)) :=
    foSubA_alpha s c d h hsc.symm hcd hch hsd hsh
  have hS_full : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (S_mid c) (foHullSA φ c d h)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hSub_s_c (ndProvA_iffRefl _ 0 _))
  have hP_full : NDProvA (CGB2AxNoPredA (M := M)) 0 (fIffA (P_mid c) (foHullPA φ c d h)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hS_full (ndProvA_iffRefl _ 0 _)))
      (ndProvA_iffRefl _ 0 _))
  have hFinal : NDProvA (CGB2AxNoPredA (M := M)) 0
      (fIffA (fAndA (P_mid c) (foHullBA φ c d)) (fAndA (foHullPA φ c d h) (foHullBA φ c d))) :=
    ndProvA_andCongr hP_full (ndProvA_iffRefl _ 0 _)
  exact ndProvA_weaken_nil Γ
    (ndProvA_impE (ndProvA_iffE1 (ndProvA_exCongr (ctxFreshA_zero c) hFinal)) hex_mid_c)

private theorem renameA_foHullBA (rArg φ c d : PAM M) :
    renameA rArg (foHullBA φ c d) = foHullBA (renameA rArg φ) (rEval rArg c) (rEval rArg d) := by
  simp [foHullBA, renameA_all, renameA_imp, renameA_neg, renameA_mem]

private theorem renameA_foHullPA (rArg φ c d h : PAM M) :
    renameA rArg (foHullPA φ c d h) =
      foHullPA (renameA rArg φ) (rEval rArg c) (rEval rArg d) (rEval rArg h) := by
  simp [foHullPA, foHullSA, foSubA, foHullBA, renameA_all, renameA_imp, renameA_neg, renameA_mem]

theorem ndProvA_rename_cgb2NoPred (rArg Γ φ : PAM M)
    (hd : NDProvA (CGB2AxNoPredA (M := M)) Γ φ) :
    NDProvA (CGB2AxNoPredA (M := M)) (ctxMapRenameA rArg Γ) (renameA rArg φ) := by
  refine ndProvA_rename paDef_cgb2AxNoPredA paDef_cgb2AxNoPredA (fun r₀ ψ₀ hψ ↦ ?_) rArg Γ φ hd
  rcases hψ with ⟨φ₀, d, h, hp₀, hd₀, hh₀, rfl⟩
  · simp only [renameA_ex, renameA_and, renameA_foHullPA, renameA_foHullBA]
    have huc : usesVarA (rEval r₀ (toCGB2A φ₀)) (renameA r₀ φ₀) = 0 := by
      rw [usesVarA_renameA]; exact usesVarA_toCGB2A_eq_zero hp₀
    exact ndProvA_gb2_hull (renameA r₀ φ₀) (rEval r₀ (toCGB2A φ₀)) (rEval r₀ d) (rEval r₀ h)
      (noPredA_renameA hp₀) huc ((rEval_inj r₀).ne hd₀) ((rEval_inj r₀).ne hh₀)

end CGB2Bridge

end OpenTuring.Theory.ZF.ORear.Internal
