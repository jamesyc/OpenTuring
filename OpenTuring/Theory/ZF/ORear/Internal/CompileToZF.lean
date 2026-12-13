/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Internal.QuantifierRules

/-! Compile internal natural deductions to O'Rear's Hilbert presentation of ZF. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section Compiler

variable {M : Type} [PAStructure M] [PAModel M]

def ctxImpStep (L : PAM M → PAM M → PAM M → Prop) (Γ w res : PAM M) : Prop :=
  (Γ = 0 ∧ res = w) ∨
  (Γ ≠ 0 ∧ L (fListTailA Γ) (mZfImp (toZFCodeA (fListHeadA Γ)) w) res)

theorem ctxImpStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w res : PAM M}
    (hm : ∀ c' a' r', c' < Γ → L₁ c' a' r' → L₂ c' a' r')
    (h : ctxImpStep L₁ Γ w res) : ctxImpStep L₂ Γ w res := by
  rcases h with h0 | ⟨hΓ, hl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hΓ, hm _ _ _ (fListTailA_lt hΓ) hl⟩

theorem ctxImpStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {Γ w r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < Γ → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : ctxImpStep L₁ Γ w r₁) (h2 : ctxImpStep L₂ Γ w r₂) : r₁ = r₂ := by
  rcases h1 with ⟨hΓ, rfl⟩ | ⟨hΓ, hl1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hΓ2, _⟩ <;> [rfl; exact absurd hΓ hΓ2]
  · rcases h2 with ⟨hΓ2, _⟩ | ⟨_, hl2⟩
    · exact absurd hΓ2 hΓ
    · exact hd _ _ _ _ (fListTailA_lt hΓ) hl1 hl2

noncomputable def ctxImpSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := ctxImpStep
  mono := ctxImpStep_mono
  det := ctxImpStep_det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    refine paDef_or
      (paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr hfa))
      (paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
        (paDef_treeLookup (paFun_proj 0) (paFun_proj 1) (paFun_proj 2) hfc
          (paFun_fListTailA hfc)
          (paFun_mPair (paFun_mPair (paFun_toZFCodeA (paFun_fListHeadA hfc)) hfa) (paFun_const 2))
          hfr))
  step_ex Γ w ih := by
    by_cases hΓ : Γ = 0
    · obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_singleton (Step := ctxImpStep) ctxImpStep_mono Γ w w (Or.inl ⟨hΓ, rfl⟩)
      exact ⟨n, a, d, res, ht, hb⟩
    · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ :=
        ih (fListTailA Γ) (fListTailA_lt hΓ) (mZfImp (toZFCodeA (fListHeadA Γ)) w)
      obtain ⟨n, a, d, res, ht, hb, _⟩ :=
        treeTrace_extend1 (Step := ctxImpStep) ctxImpStep_mono ht1 hl1 Γ w r1
          (fListTailA_lt hΓ) (fun _ hl ↦ Or.inr ⟨hΓ, hl⟩)
      exact ⟨n, a, d, res, ht, hb⟩

noncomputable def ctxImpA (Γ w : PAM M) : PAM M :=
  (ctxImpSpec M).eval Γ w

theorem paFun_ctxImpA {k : ℕ} {fΓ fw : (Fin k → PAM M) → PAM M}
    (hΓ : PAFunN k fΓ) (hw : PAFunN k fw) :
    PAFunN k (fun xs ↦ ctxImpA (fΓ xs) (fw xs)) :=
  (ctxImpSpec M).paFun_app hΓ hw

@[simp] theorem ctxImpA_zero (w : PAM M) : ctxImpA (0 : PAM M) w = w := by
  have h := (ctxImpSpec M).spec 0 w
  unfold ctxImpA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩ <;> [exact hr; exact absurd rfl h0]

@[simp] theorem ctxImpA_cons (ψ Γ w : PAM M) :
    ctxImpA (fConsA ψ Γ) w = ctxImpA Γ (mZfImp (toZFCodeA ψ) w) := by
  have h := (ctxImpSpec M).spec (fConsA ψ Γ) w
  unfold ctxImpA
  rcases h with ⟨h0, _⟩ | ⟨_, _, hr⟩
  · exact absurd h0 (fConsA_ne_zero ψ Γ)
  · rw [fListHeadA_cons, fListTailA_cons] at hr; exact hr.symm

theorem mzf_ctx_ax {Γ w : PAM M} (hw : MZFProvable w) : MZFProvable (ctxImpA Γ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ w₀ : PAM M,
    MZFProvable w₀ → MZFProvable (ctxImpA Γ₀ w₀)) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        MZFProvable (xs 1) → MZFProvable (ctxImpA (xs 0) (xs 1))) :=
      paDef_imp (paDef_mzfProvable (paFun_proj 1))
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih w₀ h ↦ ?_) Γ w hw
  by_cases h0 : Γ₀ = 0
  · subst h0; simpa
  · rw [fConsA_eta h0, ctxImpA_cons]
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ (mzf_mp (mzf_k _ _) h)

theorem mzf_ctx_map {Γ A B : PAM M} (hAB : MZFProvable (mZfImp A B))
    (hA : MZFProvable (ctxImpA Γ A)) : MZFProvable (ctxImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      MZFProvable (mZfImp A₀ B₀) → MZFProvable (ctxImpA Γ₀ A₀) → MZFProvable (ctxImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        MZFProvable (mZfImp (xs 1) (xs 2)) →
        MZFProvable (ctxImpA (xs 0) (xs 1)) → MZFProvable (ctxImpA (xs 0) (xs 2))) :=
      paDef_imp (paDef_mzfProvable (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2))
        (paFun_const 2)))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ h₁ h₂ ↦ ?_) Γ A B hAB hA
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at h₂ ⊢; exact mzf_mp h₁ h₂
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at h₂ ⊢
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ (mzf_mp (mzf_prefix _ _ _) h₁) h₂

theorem mzf_ctx_mp {Γ A B : PAM M} (h1 : MZFProvable (ctxImpA Γ (mZfImp A B)))
    (h2 : MZFProvable (ctxImpA Γ A)) : MZFProvable (ctxImpA Γ B) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ A₀ B₀ : PAM M,
      MZFProvable (ctxImpA Γ₀ (mZfImp A₀ B₀)) →
      MZFProvable (ctxImpA Γ₀ A₀) → MZFProvable (ctxImpA Γ₀ B₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        MZFProvable (ctxImpA (xs 0) (mZfImp (xs 1) (xs 2))) →
        MZFProvable (ctxImpA (xs 0) (xs 1)) → MZFProvable (ctxImpA (xs 0) (xs 2))) :=
      paDef_imp
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0)
          (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2)) (paFun_const 2))))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 1)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun A₀ ↦ forall_congr' fun B₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih A₀ B₀ ha hb ↦ ?_) Γ A B h1 h2
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at ha hb ⊢; exact mzf_mp ha hb
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at ha hb ⊢
    have hs := mzf_ctx_map (mzf_s (toZFCodeA (fListHeadA Γ₀)) A₀ B₀) ha
    exact ih (fListTailA Γ₀) (fListTailA_lt h0) _ _ hs hb

theorem mzf_ctx_hyp {φ Γ : PAM M} (h : ctxMemA φ Γ) : MZFProvable (ctxImpA Γ (toZFCodeA φ)) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ φ₀ : PAM M,
    ctxMemA φ₀ Γ₀ → MZFProvable (ctxImpA Γ₀ (toZFCodeA φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        ctxMemA (xs 1) (xs 0) → MZFProvable (ctxImpA (xs 0) (toZFCodeA (xs 1)))) :=
      paDef_imp (paDef_ctxMemA (paFun_proj 1) (paFun_proj 0))
        (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_toZFCodeA (paFun_proj 1))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun φ₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih φ₀ hm ↦ ?_) Γ φ h
  by_cases h0 : Γ₀ = 0
  · subst h0; exact False.elim ((ctxMemA_zero_iff φ₀).mp hm)
  · have hc := fConsA_eta h0
    rw [hc, ctxMemA_cons_iff] at hm
    rw [hc, ctxImpA_cons]
    rcases hm with rfl | htail
    · exact mzf_ctx_ax (mzf_id _)
    · exact mzf_ctx_map (mzf_k _ _) (ih (fListTailA Γ₀) (fListTailA_lt h0) φ₀ htail)

theorem mzf_ctx_weaken {Γ Δ w : PAM M} (hsub : CtxSubsetA Γ Δ)
    (h : MZFProvable (ctxImpA Γ w)) : MZFProvable (ctxImpA Δ w) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ Δ₀ w₀ : PAM M,
      CtxSubsetA Γ₀ Δ₀ → MZFProvable (ctxImpA Γ₀ w₀) → MZFProvable (ctxImpA Δ₀ w₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxSubsetA (xs 0) (xs 1) →
        MZFProvable (ctxImpA (xs 0) (xs 2)) → MZFProvable (ctxImpA (xs 1) (xs 2))) :=
      paDef_imp (paDef_ctxSubsetA (paFun_proj 0) (paFun_proj 1))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 1) (paFun_proj 2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun Δ₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih Δ₀ w₀ hss hd ↦ ?_) Γ Δ w hsub h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at hd; exact mzf_ctx_ax hd
  · have hc := fConsA_eta h0
    rw [hc, ctxImpA_cons] at hd
    have hhd0 : ctxMemA (fListHeadA Γ₀) (fConsA (fListHeadA Γ₀) (fListTailA Γ₀)) :=
      ctxMemA_head (fListHeadA Γ₀) (fListTailA Γ₀)
    have hhd : ctxMemA (fListHeadA Γ₀) Δ₀ := hss _ (by rw [← hc] at hhd0; exact hhd0)
    have htl : CtxSubsetA (fListTailA Γ₀) Δ₀ :=
      fun ψ hψ ↦ hss ψ (by rw [hc]; exact ctxMemA_tail hψ)
    exact mzf_ctx_mp (ih (fListTailA Γ₀) (fListTailA_lt h0) Δ₀ _ htl hd) (mzf_ctx_hyp hhd)

theorem mzf_ctx_allI {x Γ w : PAM M} (hfr : CtxFreshA x Γ)
    (h : MZFProvable (ctxImpA Γ w)) : MZFProvable (ctxImpA Γ (mZfAll x w)) := by
  have hdef : PADef1 (fun Γ₀ : PAM M ↦ ∀ x₀ w₀ : PAM M,
      CtxFreshA x₀ Γ₀ → MZFProvable (ctxImpA Γ₀ w₀) → MZFProvable (ctxImpA Γ₀ (mZfAll x₀ w₀))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        CtxFreshA (xs 1) (xs 0) → MZFProvable (ctxImpA (xs 0) (xs 2)) →
        MZFProvable (ctxImpA (xs 0) (mZfAll (xs 1) (xs 2)))) :=
      paDef_imp (paDef_ctxFreshA (paFun_proj 1) (paFun_proj 0))
        (paDef_imp (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_proj 2)))
          (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0)
            (paFun_mPair (paFun_mPair (paFun_proj 1) (paFun_proj 2)) (paFun_const 4)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun x₀ ↦ forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun Γ₀ ih x₀ w₀ hfr₀ hd ↦ ?_) Γ x w hfr h
  by_cases h0 : Γ₀ = 0
  · subst h0; simp only [ctxImpA_zero] at hd ⊢; exact mzf_gen x₀ hd
  · have hc := fConsA_eta h0
    rw [hc, ctxFreshA_cons_iff] at hfr₀
    rw [hc, ctxImpA_cons] at hd ⊢
    have hall := ih (fListTailA Γ₀) (fListTailA_lt h0) x₀ _ hfr₀.2 hd
    have hb4 := mzf_ctx_mp (mzf_ctx_ax (mzf_b4 x₀ (toZFCodeA (fListHeadA Γ₀)) w₀)) hall
    have hvac := mzf_vacuous x₀ (fListHeadA Γ₀) hfr₀.1
    exact mzf_ctx_map (mzf_mp (mzf_b1 (toZFCodeA (fListHeadA Γ₀))
      (mZfAll x₀ (toZFCodeA (fListHeadA Γ₀))) (mZfAll x₀ w₀)) hvac) hb4

/-- **Internal `NDToZF` compiler**: every `NDProvA ZFAxA Γ φ` compiles to `MZFProvable (ctxImpA Γ
(toZFCodeA φ))`. -/
theorem ndProvA_to_mzfProvable {Γ φ : PAM M} (hd : NDProvA ZFAxA Γ φ) :
    MZFProvable (ctxImpA Γ (toZFCodeA φ)) := by
  refine ndProvA_strong_ind paDef_zfAxA
    (P := fun Γ₀ φ₀ ↦ MZFProvable (ctxImpA Γ₀ (toZFCodeA φ₀)))
    (paDef_mzfProvable (paFun_ctxImpA (paFun_proj 0) (paFun_toZFCodeA (paFun_proj 1))))
    (fun Γ₀ φ₀ hs ↦ ?_) hd
  rcases hs with h1 | h2 | ⟨Γ', hsub, hl⟩ | ⟨ψ, χ, rfl, hl⟩ | ⟨ψ, h1, h2⟩ | ⟨ψ, rfl⟩ |
      ⟨ψ, rfl⟩ | ⟨x, ψ, rfl, hfr, hl⟩ | ⟨x, y, ψ, rfl, hbx, hby, hl⟩ | ⟨x, ψ, χ, rfl⟩ |
      ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ |
      ⟨x, y, p, xs, idx, _, _, rfl⟩
  · exact mzf_ctx_ax (mzf_toZFCodeA_zfAxA h1)
  · exact mzf_ctx_hyp h2
  · exact mzf_ctx_weaken hsub hl
  · rw [toZFCodeA_imp, ← ctxImpA_cons]; exact hl
  · rw [toZFCodeA_imp] at h1; exact mzf_ctx_mp h1 h2
  · rw [toZFCodeA_imp, toZFCodeA_bot]; exact mzf_ctx_ax (mzf_bot_elim _)
  · simp only [fNegA, toZFCodeA_imp, toZFCodeA_bot]; exact mzf_ctx_ax (mzf_dne_bot _)
  · rw [toZFCodeA_all]; exact mzf_ctx_allI hfr hl
  · exact mzf_ctx_map (mzf_allE hbx hby) (by rw [toZFCodeA_all] at hl; exact hl)
  · simp only [toZFCodeA_imp, toZFCodeA_all]; exact mzf_ctx_ax (mzf_b4 x _ _)
  · rw [toZFCodeA_eq]; exact mzf_ctx_ax (mzf_eqRefl x)
  · simp only [toZFCodeA_imp, toZFCodeA_eq]; exact mzf_ctx_ax (mzf_eqTrans x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_mem]; exact mzf_ctx_ax (mzf_eqMemL x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_mem]; exact mzf_ctx_ax (mzf_eqMemR x y z)
  · simp only [toZFCodeA_imp, toZFCodeA_eq, toZFCodeA_pred]
    exact mzf_ctx_ax (mzf_mp (mzf_k _ _) (mzf_bot_elim _))

/-- Internal refutation `NDProvA ZFAxA 0 (fBotA M)` implies `MZFInconsistent M`. -/
theorem ndProvA_bot_to_mzfInconsistent (h : NDProvA ZFAxA (0 : PAM M) (fBotA M)) :
    MZFInconsistent M := by
  have h1 := ndProvA_to_mzfProvable h
  rw [ctxImpA_zero, toZFCodeA_bot] at h1
  exact mzfInconsistent_iff_mzfProvable.mpr (mzf_mp (mzf_bot_elim (mZfMem 0 0)) h1)

end Compiler

end OpenTuring.Theory.ZF.ORear.Internal
