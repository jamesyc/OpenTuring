/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.GatedAxiom

/-! Compile internal CGB2 proofs to the numerical ZF calculus. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

section Compiler

variable {M : Type} [PAStructure M] [PAModel M]

private theorem freeVarsUpToA_mono_subset {K φ ψ : PAM M}
    (h : ∀ v : PAM M, v < K → hasFreeA v φ = 1 → hasFreeA v ψ = 1) :
    ∀ v : PAM M, fListHasA v (freeVarsUpToA K φ) = 1 → fListHasA v (freeVarsUpToA K ψ) = 1 := by
  intro v hv
  rcases (fListHasA_freeVarsUpToA_iff v K φ).mp hv with ⟨hvK, hfv⟩
  exact (fListHasA_freeVarsUpToA_iff v K ψ).mpr ⟨hvK, h v hvK hfv⟩

private theorem freeVarsUpToA_cI_subset (K a b t : PAM M) (ht : t = cIA (PAM M) a b)
    (v : PAM M) (hv : fListHasA v (freeVarsUpToA K (cgbDecA t)) = 1) :
    fListHasA v (fListAppendA (freeVarsUpToA K (cgbDecA a)) (freeVarsUpToA K (cgbDecA b))) = 1 := by
  rcases (fListHasA_freeVarsUpToA_iff v K (cgbDecA t)).mp hv with ⟨hvK, hfv⟩
  rw [fListHasA_append_eq_one, fListHasA_freeVarsUpToA_iff, fListHasA_freeVarsUpToA_iff]
  subst ht
  by_cases h0 : cIA (PAM M) a b = 0
  · exact absurd h0 (cIA_ne_zero a b)
  · rw [cgbDecA_cI h0, hasFreeA_imp, bOrA_eq_one_iff] at hfv
    rcases hfv with ha | hb
    · left
      rcases hasFreeA_bit v (cgbDecA a) with h0a | h1a
      · exact absurd h0a ha
      · exact ⟨hvK, h1a⟩
    · right
      rcases hasFreeA_bit v (cgbDecA b) with h0b | h1b
      · exact absurd h0b hb
      · exact ⟨hvK, h1b⟩

private theorem freeVarsUpToA_cQ_subset (K d₀ t : PAM M)
    (ψ : PAM M) (hψ : ctxMemA ψ (wfMapA K (freeVarsUpToA K (cgbDecA t)))) :
    ctxMemA ψ (fConsA (fWFA K d₀) (wfMapA K (freeVarsUpToA K (cgbDecA (cQA (PAM M) d₀ t))))) := by
  rw [ctxMemA_cons_iff]
  rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
  rcases (fListHasA_freeVarsUpToA_iff v K (cgbDecA t)).mp hv with ⟨hvK, hft⟩
  by_cases hvd : v = d₀
  · left; rw [hvd]
  · right
    refine ctxMemA_wfMapA_of ((fListHasA_freeVarsUpToA_iff v K _).mpr ⟨hvK, ?_⟩)
    rw [cgbDecA_cQ, hasFreeA_all, bAndA_eq_one_iff, ne_eq, bNotA_zero_iff, not_not, bEqA_zero_iff]
    exact ⟨hvd, by rw [hft]; exact one_ne_zero_pam⟩

private theorem freeVarsUpToA_cQ_fresh (K d₀ t : PAM M) (hd : d₀ < K) :
    CtxFreshA d₀ (wfMapA K (freeVarsUpToA K (cgbDecA (cQA (PAM M) d₀ t)))) := by
  refine ctxFreshA_wfMapA hd (fListHasA_freeVarsUpToA_zero d₀ K _ (fun _ ↦ ?_))
  rw [cgbDecA_cQ, hasFreeA_all_zero]
  exact Or.inl rfl

/-- Internal compiler from any `CertC (PAM M) n (ofNatA (PAM M) 1)` to `NDProvA ZFAxA 0 (fBotA M)`.
-/
theorem cgb2_compileA (kS : StagesKitA M) (hH : HullWFStmtA M)
    {n : PAM M} (hcert : CertC (PAM M) n (ofNatA (PAM M) 1)) :
    NDProvA (ZFAxA (M := M)) 0 (fBotA M) := by
  rcases hcert with ⟨hsteps, hlast⟩
  let len := cFstA (PAM M) n
  let a := cFstA (PAM M) (cSndA (PAM M) n)
  let b := cSndA (PAM M) (cSndA (PAM M) n)
  let K := a + 10
  have hbeta_le : ∀ i : PAM M, betaA (PAM M) a b i ≤ a := fun i ↦ by
    rw [betaA_pam_eq]
    unfold mBeta
    exact ⟨(1 + (i + 1) * b) * (a / (1 + (i + 1) * b)),
      by rw [add_comm]; exact div_add_mod_pam a (1 + (i + 1) * b)⟩
  have h10 : a < K := by simpa using pam_add_nat_lt_add a (by decide : 0 < 10)
  have h8_le : ∀ s : PAM M, s ≤ a → s + 8 ≤ K := fun s hs ↦
    le_trans (add_le_add_pam hs le_rfl) (by
      simpa using le_of_lt (pam_add_nat_lt_add a (by decide : 8 < 10)))
  have hs_lt_K : ∀ s : PAM M, s ≤ a → s < K := fun s hs ↦ lt_of_le_of_lt hs h10
  have hbetaFun : PAFunN 1 (fun xs : Fin 1 → PAM M ↦ betaA (PAM M) a b (xs 0)) :=
    paFunN_congr (fun xs ↦ (betaA_pam_eq a b (xs 0)).symm)
      (paFun_mBeta (paFun_const a) (paFun_const b) (paFun_proj (0 : Fin 1)))
  have hdef : PADef1 (fun i : PAM M ↦ i ≤ len →
      NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA (betaA (PAM M) a b i))))
        (cgbRelA K (betaA (PAM M) a b i))) :=
    paDef_imp (paDef_le (paFun_proj (0 : Fin 1)) (paFun_const len))
      (paDef_ndProvA paDef_zfAxA
        (paFun_wfMapA (paFun_const K) (paFun_freeVarsUpToA (paFun_const K)
          (paFun_cgbDecA hbetaFun)))
        (paFun_cgbRelA (paFun_const K) hbetaFun))
  have hall : ∀ i : PAM M, i ≤ len →
      NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA (betaA (PAM M) a b i))))
        (cgbRelA K (betaA (PAM M) a b i)) := by
    refine strong_ind1 hdef (fun i ih hi_le ↦ ?_)
    have hstep : IsCProofStepA (PAM M) a b i := hsteps i ((leA_pam_iff _ _).mpr hi_le)
    let s := betaA (PAM M) a b i
    change NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K (cgbDecA s))) (cgbRelA K s)
    have hsa : s ≤ a := hbeta_le i
    have hsK : s < K := hs_lt_K s hsa
    have hFreeMem : ∀ v : PAM M, hasFreeA v (cgbDecA s) = 1 →
        fListHasA v (freeVarsUpToA K (cgbDecA s)) = 1 := fun v hf ↦ by
      refine (fListHasA_freeVarsUpToA_iff v K (cgbDecA s)).mpr ⟨?_, hf⟩
      by_contra hKv
      have hge := le_of_not_gt hKv
      have hfz :=
        hasFreeA_eq_zero_of_ge (le_trans (freshVarA_cgbDecA_le s) (le_trans (le_of_lt hsK) hge))
      rw [hfz] at hf
      exact one_ne_zero_pam hf.symm
    rcases hstep with hs0 | ⟨a₀, d₀, h₀, _, _, _, hs16⟩ | ⟨d₀, h₀, _, _, hs2⟩ |
        ⟨a₀, d₀, h₀, _, _, _, hs5⟩ | ⟨a₀, d₀, h₀, u₀, _, _, _, _, hs7⟩ |
        ⟨a₀, d₀, h₀, ha₀, hd₀, hh₀, had, hah, hsG⟩ | ⟨j₁, j₂, hj₁, hj₂, hmp⟩ |
        ⟨j, d₀, hj, hd₀, hgen⟩
    · change s = 0 at hs0
      rw [hs0]
      simp only [cgbRelA, cgbDecA_zero, relKA_imp, relKA_bot]
      exact ndProvA_topI _ _
    · change s = cAxA16A (PAM M) a₀ d₀ h₀ at hs16
      rw [hs16]
      exact ax_A16A kS K a₀ d₀ h₀ (le_of_lt (by rw [← hs16]; exact hsK)) _ (by rwa [← hs16])
    · change s = cAxA2A (PAM M) d₀ h₀ at hs2
      rw [hs2]
      exact ax_A2A kS K d₀ h₀ (le_of_lt (by rw [← hs2]; exact hsK)) _ (by rwa [← hs2])
    · change s = cAxA5'A (PAM M) a₀ d₀ h₀ at hs5
      rw [hs5]
      exact ndProvA_weaken_nil _ (ax_A5A K a₀ d₀ h₀ (le_of_lt (by rw [← hs5]; exact hsK)))
    · change s = cAxA7A (PAM M) a₀ d₀ h₀ u₀ at hs7
      rw [hs7]
      exact ndProvA_weaken_nil _ (ax_A7A K a₀ d₀ h₀ u₀)
    · rw [leA_pam_iff] at ha₀ hd₀ hh₀
      have hm_le_s : max a₀ (max d₀ h₀) ≤ s := max_le ha₀ (max_le hd₀ hh₀)
      have hm8 : max a₀ (max d₀ h₀) + 8 ≤ K := h8_le _ (le_trans hm_le_s hsa)
      change s = cAxGA (PAM M) a₀ d₀ h₀ at hsG
      rw [hsG]
      exact gAx_of_hullA kS hH K a₀ d₀ h₀ had hah hm8 (le_of_lt (by rw [← hsG]; exact hsK)) _
        (by rwa [← hsG])
    · rw [ltA_pam_iff] at hj₁ hj₂
      have hj₁_le : j₁ ≤ len := le_trans (le_of_lt hj₁) hi_le
      have hj₂_le : j₂ ≤ len := le_trans (le_of_lt hj₂) hi_le
      have d1 := ih j₁ hj₁ hj₁_le
      have d2 := ih j₂ hj₂ hj₂_le
      let L := freeVarsUpToA K (cgbDecA (betaA (PAM M) a b j₂))
      let S := freeVarsUpToA K (cgbDecA s)
      have d1' : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (cgbRelA K (betaA (PAM M) a b j₁)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) d1
        rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
        exact ctxMemA_wfMapA_of
          (freeVarsUpToA_cI_subset K (betaA (PAM M) a b j₂) s (betaA (PAM M) a b j₁) hmp v hv)
      have d2' : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (cgbRelA K (betaA (PAM M) a b j₂)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) d2
        rcases (ctxMemA_wfMapA_iff K ψ _).mp hψ with ⟨v, hv, rfl⟩
        exact ctxMemA_wfMapA_of ((fListHasA_append_eq_one v L S).mpr (Or.inl hv))
      have d_imp : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S))
          (fImpA (cgbRelA K (betaA (PAM M) a b j₂)) (cgbRelA K s)) := by
        rw [show betaA (PAM M) a b j₁ = cIA (PAM M) (betaA (PAM M) a b j₂) s from hmp] at d1'
        exact ndProvA_impE
          (ndProvA_iffE1 (cgbRelA_cI_iff K (betaA (PAM M) a b j₂) s (wfMapA K (fListAppendA L S))))
            d1'
      exact ndDischargeListA kS S (cgbRelA K s) L
        (fun v hv ↦ ((fListHasA_freeVarsUpToA_iff v K _).mp hv).1)
        (fun v hvL hf ↦ by
          have hvK : v < K := ((fListHasA_freeVarsUpToA_iff v K _).mp hvL).1
          rw [cgbRelA_hasFree (le_of_lt hsK) hvK] at hf
          exact (fListHasA_freeVarsUpToA_iff v K _).mpr ⟨hvK, hf⟩)
        (ndProvA_impE d_imp d2')
    · rw [ltA_pam_iff] at hj
      have hj_le : j ≤ len := le_trans (le_of_lt hj) hi_le
      have dj := ih j hj hj_le
      rw [leA_pam_iff] at hd₀
      have hdK : d₀ < K := lt_of_le_of_lt hd₀ hsK
      have dj' : NDProvA (ZFAxA (M := M))
          (fConsA (fWFA K d₀) (wfMapA K (freeVarsUpToA K (cgbDecA s))))
          (cgbRelA K (betaA (PAM M) a b j)) := by
        refine ndProvA_weaken (fun ψ hψ ↦ ?_) dj
        rw [show s = cQA (PAM M) d₀ (betaA (PAM M) a b j) from hgen]
        exact freeVarsUpToA_cQ_subset K d₀ (betaA (PAM M) a b j) ψ hψ
      have hsf : CtxFreshA d₀ (wfMapA K (freeVarsUpToA K (cgbDecA s))) := by
        rw [show s = cQA (PAM M) d₀ (betaA (PAM M) a b j) from hgen]
        exact freeVarsUpToA_cQ_fresh K d₀ (betaA (PAM M) a b j) hdK
      have hall' := ndProvA_allI hsf (ndProvA_impI dj')
      have hgen' : s = cQA (PAM M) d₀ (betaA (PAM M) a b j) := hgen
      rw [hgen'] at hall'
      rw [hgen', cgbRelA_cQ]
      exact hall'
  have hfin := hall len le_rfl
  have h1 : ofNatA (PAM M) 1 = (1 : PAM M) := by simp [ofNatA_pam]
  change betaA (PAM M) a b len = ofNatA (PAM M) 1 at hlast
  rw [hlast, h1, cgbDecA_one, freeVarsUpToA_bot, wfMapA_zero, cgbRelA_one] at hfin
  exact hfin

/-- Main internal compiler theorem: `CInconsistentA (PAM M) → NDProvA ZFAxA 0 (fBotA M)`. -/
theorem cgb2_inconsistentA (kS : StagesKitA M) (hH : HullWFStmtA M)
    (hc : OpenTuring.Arithmetic.Model.CInconsistentA (PAM M)) :
    NDProvA (ZFAxA (M := M)) 0 (fBotA M) :=
  let ⟨_, hcert⟩ := hc
  cgb2_compileA kS hH hcert

end Compiler

end OpenTuring.Theory.ZF.ORear.Internal
