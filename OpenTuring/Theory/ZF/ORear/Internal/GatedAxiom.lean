/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.RelativizedAxioms

/-! Interpret the gated axiom using the internal hull. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

section GTemplate

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def gTmplMdhA (d h : PAM M) : PAM M :=
  if d = h then fBotA M else fMemA d h

noncomputable def gTmplBA (K a d ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA
    (fMemA d a))))))))

noncomputable def gTmplSubA (K a d h : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (fMemA a h) (fMemA a d)))

noncomputable def gTmplSA (K a d h ψ : PAM M) : PAM M :=
  fAllA h (fImpA (fWFA K h) (fImpA (gTmplSubA K a d h) (gTmplBA K a d ψ)))

noncomputable def gTmplPA (K a d h ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K a d h ψ)
    (fNegA ψ))))
    (fNegA (fMemA d a))))

noncomputable def gTmplCoreA (K a d h ψ : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (gTmplPA K a d h ψ) (fNegA (gTmplBA K a d ψ))))

noncomputable def gTemplateA (K a d h ψ : PAM M) : PAM M :=
  fNegA (fImpA (fImpA (fNegA (fEqA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fEqA h d)))))
    (fImpA (fImpA (gTmplMdhA d h) (fAllA a (fImpA (fWFA K a) (gTmplMdhA d h))))
      (gTmplCoreA K a d h ψ)))

private noncomputable def gTClos2A (K ψ d h C u p w : PAM M) : PAM M :=
  fAllA p (fImpA (fWFA K p) (fImpA (fSubA K p u)
    (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
      (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p)))))))

private theorem gT_fSub_hasFree {x a b K : PAM M} (hxa : x ≠ a) (hxb : x ≠ b) (hxK : x < K) :
    hasFreeA x (fSubA K a b) = 0 := by
  simp [fSubA, bAndA_zero_iff, bNotA_zero_iff, bOrA_zero_iff,
    bEqA_zero_iff, ne_of_lt hxK, hxa, hxb]

private theorem gT_fSub_hasBound {x a b K : PAM M} (hxK : x < K) :
    hasBoundA x (fSubA K a b) = 0 := by
  simp [fSubA, bOrA_zero_iff, bEqA_zero_iff, ne_of_lt hxK]

private theorem gT_fSub_subst_left {K a b x y : PAM M} (hbx : b ≠ x) (hxK : x < K) :
    substA x y (fSubA K a b) = fSubA K (if a = x then y else a) b := by
  have hKx : K ≠ x := ne_of_gt hxK
  simp [fSubA, hKx, hbx]

private theorem gT_fSub_subst_right {K a b x y : PAM M} (hax : a ≠ x) (hxK : x < K) :
    substA x y (fSubA K a b) = fSubA K a (if b = x then y else b) := by
  have hKx : K ≠ x := ne_of_gt hxK
  simp [fSubA, hKx, hax]

private theorem gT_psi2_hasBound {v ψ d h u p : PAM M} :
    hasBoundA v (psi2A ψ d h u p) = hasBoundA v ψ := by
  simp [psi2A, hasBoundA_substA]

private theorem gT_psi2_usesVar {v ψ d h u p : PAM M} (hvu : v ≠ u) (hvp : v ≠ p)
    (hψv : usesVarA v ψ = 0) : usesVarA v (psi2A ψ d h u p) = 0 := by
  unfold psi2A
  by_cases hvh : v = h
  · subst hvh
    exact usesVarA_substA_self hvp
      (by rw [hasBoundA_substA]; exact hasBoundA_eq_zero_of_usesVarA hψv)
  · rw [usesVarA_substA_ne hvh hvp]
    by_cases hvd : v = d
    · subst hvd; exact usesVarA_substA_self hvu (hasBoundA_eq_zero_of_usesVarA hψv)
    · rw [usesVarA_substA_ne hvd hvu]; exact hψv

private theorem gT_psi2_hasFree_d {ψ d h u p : PAM M} (hdh : d ≠ h) (hdp : d ≠ p) (hdu : d ≠ u)
    (hψbu : hasBoundA u ψ = 0) :
    hasFreeA d (psi2A ψ d h u p) = 0 := by
  unfold psi2A
  rw [hasFreeA_substA_ne hdh hdp]
  exact hasFreeA_substA_self hdu hψbu

private theorem gT_psi2_subst_u {ψ : PAM M} {d h u p : PAM M} (hdh : d ≠ h) (huh : u ≠ h)
    (hup : u ≠ p) (hψu : usesVarA u ψ = 0) :
    substA u d (psi2A ψ d h u p) = substA h p ψ := by
  unfold psi2A
  rw [substA_comm huh.symm hdh.symm hup.symm, substA_cancel hψu, substA_self]

private theorem gT_psi2_subst_p {ψ : PAM M} {d h w p : PAM M} (hpw : p ≠ w)
    (hψp : usesVarA p ψ = 0) :
    substA p h (psi2A ψ d h w p) = substA d w ψ := by
  unfold psi2A
  have hup : usesVarA p (substA d w ψ) = 0 := by
    by_cases hpd : p = d
    · subst hpd; exact usesVarA_substA_self hpw (hasBoundA_eq_zero_of_usesVarA hψp)
    · rw [usesVarA_substA_ne hpd hpw]; exact hψp
  rw [substA_cancel hup, substA_self]

private theorem gT_seed_hasFree_d {K ψ d C w : PAM M} (hd : d < K) (hdw : d ≠ w)
    (hdC : d ≠ C) (hψbw : hasBoundA w ψ = 0) :
    hasFreeA d (hullSeedA K ψ d C w) = 0 := by
  have h1 : hasFreeA d (substA d w ψ) = 0 := hasFreeA_substA_self hdw hψbw
  simp only [hullSeedA, hasFreeA_imp_zero, hasFreeA_ex_zero, hasFreeA_and_zero,
    hasFreeA_mem_zero, fWFA_hasFree hdw hd, h1, ne_eq, hdw, hdC, not_false_eq_true, and_self,
    or_true]

private theorem gT_clos_hasFree_d {K ψ d h C u p w : PAM M} (hd : d < K)
    (hdh : d ≠ h) (hdC : d ≠ C) (hdu : d ≠ u) (hdp : d ≠ p) (hdw : d ≠ w)
    (hψbu : hasBoundA u ψ = 0) (hψbw : hasBoundA w ψ = 0) :
    hasFreeA d (hullClosA K ψ d h C u p w) = 0 := by
  have hf1 : hasFreeA d (psi2A ψ d h u p) = 0 := gT_psi2_hasFree_d hdh hdp hdu hψbu
  have hf2 : hasFreeA d (psi2A ψ d h w p) = 0 := gT_psi2_hasFree_d hdh hdp hdw hψbw
  simp only [hullClosA, hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_and_zero, hasFreeA_ex_zero,
    hasFreeA_mem_zero, fWFA_hasFree hdu hd, fWFA_hasFree hdp hd, fWFA_hasFree hdw hd,
    hf1, hf2, gT_fSub_hasFree hdp hdu hd, ne_eq, hdu, hdC, hdp, hdw, not_false_eq_true, and_self,
    or_true]

private theorem gT_seed_to_B {K d C w : PAM M} {ψ : PAM M} (hd : d < K) (hw : w < K)
    (hCd : C ≠ d) (hwd : w ≠ d) (hwC : w ≠ C) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (hullSeedA K ψ d C w) (gTmplBA K C d ψ)) := by
  have hdw : d ≠ w := hwd.symm
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  have hψfw : hasFreeA w ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψw
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_seed_hasFree_d hd hdw hCd.symm hψbw
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have e1 : substA w d (fAndA (fWFA K w) (substA d w ψ)) = fAndA (fWFA K d) ψ := by
      rw [substA_and, fWFA_subst_self d hw, substA_cancel hψw, substA_self]
    have hb1 : hasBoundA w (fAndA (fWFA K w) (substA d w ψ)) = 0 := by
      rw [hasBoundA_and_zero]
      exact ⟨fWFA_hasBound hw, by rw [hasBoundA_substA]; exact hψbw⟩
    have hb2 : hasBoundA d (fAndA (fWFA K w) (substA d w ψ)) = 0 := by
      rw [hasBoundA_and_zero]
      exact ⟨fWFA_hasBound hd, by rw [hasBoundA_substA]; exact hψbd⟩
    have hex : NDProvA (ZFAxA (M := M))
        (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))
        (fExA w (fAndA (fWFA K w) (substA d w ψ))) :=
      ndProvA_exI hb1 hb2 (by rw [e1]; exact ndProvA_andI hyp1A hyp0A)
    have hex2 : NDProvA (ZFAxA (M := M))
        (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))
        (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ)))) :=
      ndProvA_impE hyp2A hex
    refine ndProvA_exE (x := w) (fun χ hχ ↦ ?_) ?_ hex2 ?_
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · exact hψfw
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | hχ''
        · exact fWFA_hasFree hwd hw
        · rw [ctxMemA_cons_iff] at hχ''
          rcases hχ'' with rfl | h0
          · simp only [hullSeedA, hasFreeA_imp_zero, hasFreeA_ex_zero]
            exact ⟨Or.inl trivial, Or.inl trivial⟩
          · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · simp only [hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_neg, hasFreeA_mem_zero,
        fWFA_hasFree hwd hw, hψfw, ne_eq, hwd, hwC, not_false_eq_true, and_self, or_true]
    · refine ndProvA_notI ?_
      have e2 : substA d w (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) =
          fImpA (fWFA K w) (fImpA (substA d w ψ) (fNegA (fMemA w C))) := by
        simp only [substA_imp, substA_neg, substA_mem, fWFA_subst_self w hd, ite_true,
          ite_eq_right hCd]
      have hb_all1 : hasBoundA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) = 0 := by
        simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_mem, fWFA_hasBound hd, hψbd,
          and_self]
      have hb_all2 : hasBoundA w (fImpA (fWFA K d) (fImpA ψ (fNegA (fMemA d C)))) = 0 := by
        simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_mem, fWFA_hasBound hw, hψbw,
          and_self]
      have hi := ndProvA_allE (x := d) (y := w) hb_all1 hb_all2
        (hyp0A (Ax := ZFAxA (M := M))
          (Γ := fConsA (fAndA (fWFA K w) (fAndA (fMemA w C) (substA d w ψ)))
            (fConsA ψ (fConsA (fWFA K d) (fConsA (hullSeedA K ψ d C w) 0)))))
      rw [e2] at hi
      exact ndProvA_notE
        (ndProvA_impE (ndProvA_impE hi (ndProvA_andE1 hyp1A)) (ndProvA_andE2 (ndProvA_andE2 hyp1A)))
        (ndProvA_andE1 (ndProvA_andE2 hyp1A))

private theorem gT_pull {Ax : PAM M → Prop} (hAx : PADef1 Ax) {K a d h : PAM M} {ψ : PAM M} :
    NDProvA Ax 0 (fImpA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K a d h ψ) (fNegA ψ))))
      (fImpA (gTmplSA K a d h ψ) (fAllA h (fImpA (fWFA K h) (fNegA ψ))))) := by
  refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [gTmplSA, hasFreeA_all_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · simp only [hasFreeA_all_zero]; exact Or.inl trivial
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any hAx _ hyp2A) hyp0A) hyp1A

private theorem gT_noWit {Ax : PAM M → Prop} {K h p : PAM M} {ψ : PAM M}
    (hp : p < K) (hh : h < K) (hph : p ≠ h) (hψp : usesVarA p ψ = 0)
    (hψbh : hasBoundA h ψ = 0) :
    NDProvA Ax 0 (fImpA (fAllA h (fImpA (fWFA K h) (fNegA ψ)))
      (fNegA (fExA p (fAndA (fWFA K p) (substA h p ψ))))) := by
  have hψbp : hasBoundA p ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψp
  have hψfp : hasFreeA p ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_impI (ndProvA_notE hyp0A (ndProvA_allI (fun χ hχ ↦
    ?_) (ndProvA_notI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_ex_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · simp only [hasFreeA_neg, hasFreeA_all_zero, hasFreeA_imp_zero, fWFA_hasFree hph hp, hψfp]
        exact Or.inr ⟨trivial, trivial⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have e : substA h p (fImpA (fWFA K h) (fNegA ψ)) = fImpA (fWFA K p) (fNegA (substA h p ψ)) := by
      simp [substA_imp, substA_neg, fWFA_subst_self p hh]
    have hb1 : hasBoundA h (fImpA (fWFA K h) (fNegA ψ)) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, fWFA_hasBound hh, hψbh, and_self]
    have hb2 : hasBoundA p (fImpA (fWFA K h) (fNegA ψ)) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_neg, fWFA_hasBound hp, hψbp, and_self]
    have hi := ndProvA_allE (x := h) (y := p) hb1 hb2
      (hyp2A (Ax := Ax) (Γ := 0) (a := fAndA (fWFA K p) (substA h p ψ))
        (b := fExA p (fAndA (fWFA K p) (substA h p ψ))))
    rw [e] at hi
    exact ndProvA_notE (ndProvA_impE hi (ndProvA_andE1 hyp0A)) (ndProvA_andE2 hyp0A)

private theorem gT_noWit_eq {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    {K d p : PAM M} {ψ : PAM M} (hp : p < K) (hpd : p ≠ d) (hψp : usesVarA p ψ = 0) :
    NDProvA Ax 0 (fImpA (fWFA K d) (fImpA (fAllA d (fImpA (fWFA K d) (fNegA ψ)))
      (fNegA (fExA p (fAndA (fWFA K p) ψ))))) := by
  have hψfp : hasFreeA p ψ = 0 := hasFreeA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_impI (ndProvA_impI (ndProvA_notE hyp0A (ndProvA_allI (fun χ hχ ↦
    ?_) (ndProvA_notI ?_)))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_ex_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | hχ''
      · simp only [hasFreeA_neg, hasFreeA_all_zero, hasFreeA_imp_zero, fWFA_hasFree hpd hp, hψfp]
        exact Or.inr ⟨trivial, trivial⟩
      · rw [ctxMemA_cons_iff] at hχ''
        rcases hχ'' with rfl | h0
        · exact fWFA_hasFree hpd hp
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_allE_same_any hAx _ hyp2A) hyp3A) (ndProvA_andE2 hyp0A)

private theorem gT_sub_to_fSub (kS : StagesKitA M) {K a d h : PAM M}
    (ha : a < K) (hd : d < K) (hh : h < K) (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K h) (fImpA (gTmplSubA K a d h) (fSubA K h d))) := by
  have hall : NDProvA (ZFAxA (M := M)) (fConsA (gTmplSubA K a d h) (fConsA (fWFA K h) 0))
      (fAllA a (fImpA (fMemA a h) (fMemA a d))) := by
    refine ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI ?_)
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · simp only [gTmplSubA, hasFreeA_all_zero]; exact Or.inl trivial
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | h0
        · exact fWFA_hasFree hah ha
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · have hWa : NDProvA (ZFAxA (M := M))
          (fConsA (fMemA a h) (fConsA (gTmplSubA K a d h) (fConsA (fWFA K h) 0))) (fWFA K a) :=
        ndProvA_impE (ndProvA_impE (kS.elem _ K h a hh ha hah.symm) hyp2A) hyp0A
      exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp1A) hWa) hyp0A
  have haK : a ≠ K := ne_of_lt ha
  have hhK : h ≠ K := ne_of_lt hh
  have hdK : d ≠ K := ne_of_lt hd
  have hren : NDProvA (ZFAxA (M := M)) 0
      (fIffA (fSubA K h d) (fAllA a (substA K a (fImpA (fMemA K h) (fMemA K d))))) :=
    ndProvA_alphaRename 0 K a (fImpA (fMemA K h) (fMemA K d))
      (by simp only [hasBoundA_imp_zero, hasBoundA_mem, and_self])
      (by simp only [hasBoundA_imp_zero, hasBoundA_mem, and_self])
      (by
        simp only [usesVarA_imp, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff]
        exact ⟨⟨haK, hah⟩, haK, had⟩)
  have e : substA K a (fImpA (fMemA K h) (fMemA K d)) = fImpA (fMemA a h) (fMemA a d) := by
    simp only [substA_imp, substA_mem, ite_true, ite_eq_right hhK, ite_eq_right hdK]
  rw [e] at hren
  exact ndProvA_impI (ndProvA_impI (ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE2 hren)) hall))

private theorem gT_C2_body_subst {K ψ d h C p w : PAM M} (_hh : h < K) (hp : p < K)
    (hdp : d ≠ p) (hwp : w ≠ p) (hCp : C ≠ p) (hψp : usesVarA p ψ = 0) :
    substA p h (fImpA (fWFA K p) (fImpA (fSubA K p d)
      (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
        (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) =
      fImpA (fWFA K h) (fImpA (fSubA K h d) (hullSeedA K ψ d C w)) := by
  simp only [substA_imp, substA_ex, substA_and, substA_mem]
  rw [ite_eq_right hwp, fWFA_subst_self h hp, fWFA_subst_ne h hwp.symm hp,
    gT_fSub_subst_left hdp hp, ite_eq_left rfl, gT_psi2_subst_p hwp.symm hψp,
    ite_eq_right hwp, ite_eq_right hwp, ite_eq_right hCp]
  rfl

private theorem gT_C2_to_S (kS : StagesKitA M) {K ψ d h C p w : PAM M}
    (hd : d < K) (hh : h < K) (hC : C < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCp : C ≠ p) (hCw : C ≠ w) (hpw : p ≠ w)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTClos2A K ψ d h C d p w) (gTmplSA K C d h ψ)) := by
  have hψbp : hasBoundA p ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψp
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · have hpf : hasFreeA h (psi2A ψ d h w p) = 0 := by
        unfold psi2A; exact hasFreeA_substA_self hph.symm (by rw [hasBoundA_substA]; exact hψbp)
      simp only [gTClos2A, hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_ex_zero,
        hasFreeA_and_zero, hasFreeA_mem_zero, fWFA_hasFree hph.symm hh, fWFA_hasFree hwh.symm hh,
        gT_fSub_hasFree hph.symm hdh.symm hh, hpf, ne_eq, hph.symm, hwh.symm, hCh.symm,
        not_false_eq_true, and_self, or_true]
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have hfs : NDProvA (ZFAxA (M := M))
        (fConsA (gTmplSubA K C d h) (fConsA (fWFA K h) (fConsA (gTClos2A K ψ d h C d p w) 0)))
        (fSubA K h d) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _ (gT_sub_to_fSub kS hC hd hh hCd hCh)) hyp1A)
        hyp0A
    have hb1 : hasBoundA p (fImpA (fWFA K p) (fImpA (fSubA K p d)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_mem,
        fWFA_hasBound hp, gT_fSub_hasBound hp, gT_psi2_hasBound,
        ne_eq, hpw, hψbp, not_false_eq_true, and_self]
    have hb2 : hasBoundA h (fImpA (fWFA K p) (fImpA (fSubA K p d)
        (fImpA (fExA w (fAndA (fWFA K w) (psi2A ψ d h w p)))
          (fExA w (fAndA (fWFA K w) (fAndA (fMemA w C) (psi2A ψ d h w p))))))) = 0 := by
      simp only [hasBoundA_imp_zero, hasBoundA_ex_zero, hasBoundA_and_zero, hasBoundA_mem,
        fWFA_hasBound hh, gT_fSub_hasBound hh, gT_psi2_hasBound,
        ne_eq, hwh.symm, hψbh, not_false_eq_true, and_self]
    have hi := ndProvA_allE (x := p) (y := h) hb1 hb2
      (hyp2A (Ax := ZFAxA (M := M)) (Γ := 0) (a := gTmplSubA K C d h) (b := fWFA K h)
        (c := gTClos2A K ψ d h C d p w))
    rw [gT_C2_body_subst hh hp hpd.symm hpw.symm hCp hψp] at hi
    have hseed := ndProvA_impE (ndProvA_impE hi hyp1A) hfs
    exact ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw hCd hwd hCw.symm hψw hψbd)) hseed

private theorem gT_clos_body_subst {K ψ d h C u p w : PAM M} (_hd : d < K) (hu : u < K)
    (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w) (hCu : C ≠ u)
    (hψu : usesVarA u ψ = 0) (_hψbd : hasBoundA d ψ = 0) (_hψbh : hasBoundA h ψ = 0) :
    substA u d (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) =
      fImpA (fWFA K d) (fImpA (fMemA d C)
        (fAndA (fExA p (fAndA (fWFA K p) (substA h p ψ))) (gTClos2A K ψ d h C d p w))) := by
  have hu2 : hasFreeA u (psi2A ψ d h w p) = 0 :=
    hasFreeA_eq_zero_of_usesVarA (gT_psi2_usesVar huw hup hψu)
  simp only [substA_imp, substA_mem, substA_and, substA_ex, substA_all, gTClos2A,
    ite_true, ite_eq_right hCu, ite_eq_right hup.symm, ite_eq_right huw.symm,
    fWFA_subst_self d hu, fWFA_subst_ne d hup hu, fWFA_subst_ne d huw hu,
    gT_psi2_subst_u hdh huh hup hψu, gT_fSub_subst_right hup.symm hu, substA_noop hu2]

private theorem gT_clos_inst {Γ K ψ d h C u p w : PAM M}
    (hd : d < K) (hu : u < K) (hdh : d ≠ h) (huh : u ≠ h) (hup : u ≠ p) (huw : u ≠ w)
    (hpd : p ≠ d) (hwd : w ≠ d) (hCu : C ≠ u)
    (hψu : usesVarA u ψ = 0) (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0)
    (hcl : NDProvA (ZFAxA (M := M)) Γ (hullClosA K ψ d h C u p w))
    (hWd : NDProvA (ZFAxA (M := M)) Γ (fWFA K d))
    (hm : NDProvA (ZFAxA (M := M)) Γ (fMemA d C)) :
    NDProvA (ZFAxA (M := M)) Γ
      (fAndA (fExA p (fAndA (fWFA K p) (substA h p ψ))) (gTClos2A K ψ d h C d p w)) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hb1 : hasBoundA u (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) = 0 := by
    simp only [gTClos2A, hasBoundA_imp_zero, hasBoundA_mem, hasBoundA_and_zero, hasBoundA_ex_zero,
      hasBoundA_all_zero, fWFA_hasBound hu, gT_fSub_hasBound hu, gT_psi2_hasBound,
      ne_eq, hup, huw, hψbu, not_false_eq_true, and_self]
  have hb2 : hasBoundA d (fImpA (fWFA K u) (fImpA (fMemA u C)
      (fAndA (fExA p (fAndA (fWFA K p) (psi2A ψ d h u p))) (gTClos2A K ψ d h C u p w)))) = 0 := by
    simp only [gTClos2A, hasBoundA_imp_zero, hasBoundA_mem, hasBoundA_and_zero, hasBoundA_ex_zero,
      hasBoundA_all_zero, fWFA_hasBound hd, gT_fSub_hasBound hd, gT_psi2_hasBound,
      ne_eq, hpd.symm, hwd.symm, hψbd, not_false_eq_true, and_self]
  have hi := ndProvA_allE (x := u) (y := d) hb1 hb2 hcl
  rw [gT_clos_body_subst hd hu hdh huh hup huw hCu hψu hψbd hψbh] at hi
  exact ndProvA_impE (ndProvA_impE hi hWd) hm

private theorem gT_clos_to_P (kS : StagesKitA M) {K ψ d h C u p w : PAM M}
    (hd : d < K) (hh : h < K) (hC : C < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCh : C ≠ h) (hCu : C ≠ u) (hCp : C ≠ p) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d)
    (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (hullClosA K ψ d h C u p w) (gTmplPA K C d h ψ)) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI (ndProvA_notI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_clos_hasFree_d hd hdh hCd.symm hud.symm hpd.symm hwd.symm hψbu hψbw
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · let Γ := fConsA (fMemA d C)
        (fConsA (fAllA h (fImpA (fWFA K h) (fImpA (gTmplSA K C d h ψ) (fNegA ψ))))
          (fConsA (fWFA K d) (fConsA (hullClosA K ψ d h C u p w) 0)))
    have hc := gT_clos_inst (Γ := Γ) hd hu hdh huh hup huw hpd hwd hCu hψu hψbd hψbh
      hyp3A hyp2A hyp0A
    have hS : NDProvA (ZFAxA (M := M)) Γ (gTmplSA K C d h ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_C2_to_S kS hd hh hC hp hw hdh hCd hCh hCp hCw
        hpw hpd hph hwd hwh hψp hψw hψbd hψbh)) (ndProvA_andE2 hc)
    have hAll : NDProvA (ZFAxA (M := M)) Γ (fAllA h (fImpA (fWFA K h) (fNegA ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_pull paDef_zfAxA)) hyp1A) hS
    have hNW : NDProvA (ZFAxA (M := M)) Γ (fNegA (fExA p (fAndA (fWFA K p) (substA h p ψ)))) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_noWit hp hh hph hψp hψbh)) hAll
    exact ndProvA_notE hNW (ndProvA_andE1 hc)

private theorem gT_B_to_S_eq {Ax : PAM M → Prop} {K C d : PAM M} {ψ : PAM M} :
    NDProvA Ax 0 (fImpA (gTmplBA K C d ψ) (gTmplSA K C d d ψ)) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI hyp2A)))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [gTmplBA, hasFreeA_all_zero]; exact Or.inl trivial
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_clos_to_P_eq {K ψ d h C u p w : PAM M}
    (hd : d < K) (hu : u < K) (hp : p < K) (hw : w < K)
    (hdh : d ≠ h) (hCd : C ≠ d) (hCu : C ≠ u) (hCw : C ≠ w)
    (hup : u ≠ p) (huw : u ≠ w) (hud : u ≠ d) (huh : u ≠ h) (hpd : p ≠ d) (hwd : w ≠ d)
    (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0) (hψw : usesVarA w ψ = 0)
    (hψh : usesVarA h ψ = 0) (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0
      (fImpA (hullSeedA K ψ d C w) (fImpA (hullClosA K ψ d h C u p w) (gTmplPA K C d d ψ))) := by
  have hψbu : hasBoundA u ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψu
  have hψbw : hasBoundA w ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψw
  have hψbh : hasBoundA h ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψh
  refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
      (ndProvA_impI (ndProvA_impI (ndProvA_notI ?_)))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · exact gT_clos_hasFree_d hd hdh hCd.symm hud.symm hpd.symm hwd.symm hψbu hψbw
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · exact gT_seed_hasFree_d hd hwd.symm hCd.symm hψbw
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · let Γ := fConsA (fMemA d C)
        (fConsA (fAllA d (fImpA (fWFA K d) (fImpA (gTmplSA K C d d ψ) (fNegA ψ))))
          (fConsA (fWFA K d) (fConsA (hullClosA K ψ d h C u p w)
            (fConsA (hullSeedA K ψ d C w) 0))))
    have hc := gT_clos_inst (Γ := Γ) hd hu hdh huh hup huw hpd hwd hCu hψu hψbd hψbh
      hyp3A hyp2A hyp0A
    rw [substA_noop (hasFreeA_eq_zero_of_usesVarA hψh)] at hc
    have hB : NDProvA (ZFAxA (M := M)) Γ (gTmplBA K C d ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ (gT_seed_to_B hd hw hCd hwd hCw.symm hψw hψbd)) hyp4A
    have hS : NDProvA (ZFAxA (M := M)) Γ (gTmplSA K C d d ψ) :=
      ndProvA_impE (ndProvA_weaken_nil Γ gT_B_to_S_eq) hB
    have hAll : NDProvA (ZFAxA (M := M)) Γ (fAllA d (fImpA (fWFA K d) (fNegA ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_pull paDef_zfAxA)) hyp1A) hS
    have hNW : NDProvA (ZFAxA (M := M)) Γ (fNegA (fExA p (fAndA (fWFA K p) ψ))) :=
      ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil Γ (gT_noWit_eq paDef_zfAxA hp hpd hψp)) hyp2A)
        hAll
    exact ndProvA_notE hNW (ndProvA_andE1 hc)

private theorem gT_core_neg (kS : StagesKitA M) (hH : HullWFStmtA M)
    {K a d h u p w ψ : PAM M}
    (hψK : freshVarA ψ ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : usesVarA a ψ = 0) (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0)
    (hψw : usesVarA w ψ = 0) (hψbd : hasBoundA d ψ = 0) (hψbh : hasBoundA h ψ = 0) :
    NDProvA (ZFAxA (M := M)) (fConsA (fWFA K h) 0) (fNegA (gTmplCoreA K a d h ψ)) := by
  refine ndProvA_notI ?_
  have hull := hH (fConsA (gTmplCoreA K a d h ψ) (fConsA (fWFA K h) 0))
    K ψ d h a u p w hψK hd hh ha hu hp hw hdh had hah hau hap haw hup huw hpw
    hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh hyp1A
  refine ndProvA_exE (x := a) (fun χ hχ ↦ ?_) (hasFreeA_bot a) hull ?_
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [gTmplCoreA, hasFreeA_all_zero]; exact Or.inl trivial
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · exact fWFA_hasFree hah ha
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE
      (ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp1A) (ndProvA_andE1 hyp0A))
        (ndProvA_impE (ndProvA_weaken_nil _
          (gT_clos_to_P kS hd hh ha hu hp hw hdh had hah hau hap haw
          hup huw hpw hud huh hpd hph hwd hwh hψu hψp hψw hψbd hψbh)) (ndProvA_andE1
            (ndProvA_andE2 hyp0A))))
      (ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw had hwd haw.symm hψw hψbd))
        (ndProvA_andE2 (ndProvA_andE2 hyp0A)))

private theorem gT_core_eq_hasFree {K a d h ψ : PAM M} (hh : h < K) (hha : h ≠ a)
    (hhd : h ≠ d) (hψh : hasFreeA h ψ = 0) : hasFreeA h (gTmplCoreA K a d d ψ) = 0 := by
  simp only [gTmplCoreA, gTmplPA, gTmplSA, gTmplSubA, gTmplBA,
    hasFreeA_all_zero, hasFreeA_imp_zero, hasFreeA_neg, hasFreeA_mem_zero,
    fWFA_hasFree hha hh, fWFA_hasFree hhd hh, hψh,
    ne_eq, hha, hhd, not_false_eq_true, and_self, or_true]

private theorem gT_core_neg_eq (kS : StagesKitA M) (hH : HullWFStmtA M)
    {K a d h u p w ψ : PAM M}
    (hψK : freshVarA ψ ≤ K) (ha : a < K) (hd : d < K) (hh : h < K) (hu : u < K) (hp : p < K)
    (hw : w < K) (hdh : d ≠ h) (had : a ≠ d) (hah : a ≠ h) (hau : a ≠ u) (hap : a ≠ p)
    (haw : a ≠ w) (hup : u ≠ p) (huw : u ≠ w) (hpw : p ≠ w) (hud : u ≠ d) (huh : u ≠ h)
    (hpd : p ≠ d) (hph : p ≠ h) (hwd : w ≠ d) (hwh : w ≠ h)
    (hψa : usesVarA a ψ = 0) (hψu : usesVarA u ψ = 0) (hψp : usesVarA p ψ = 0)
    (hψw : usesVarA w ψ = 0) (hψh : usesVarA h ψ = 0) (hψbd : hasBoundA d ψ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fNegA (gTmplCoreA K a d d ψ)) := by
  have hψbh : hasBoundA h ψ = 0 := hasBoundA_eq_zero_of_usesVarA hψh
  refine ndProvA_notI ?_
  refine ndProvA_exE (x := h) (fun χ hχ ↦ ?_) (hasFreeA_bot h)
      (kS.nonempty (fConsA (gTmplCoreA K a d d ψ) 0) K h hh) ?_
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact gT_core_eq_hasFree hh hah.symm hdh.symm (hasFreeA_eq_zero_of_usesVarA hψh)
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · have hull := hH (fConsA (fWFA K h) (fConsA (gTmplCoreA K a d d ψ) 0))
      K ψ d h a u p w hψK hd hh ha hu hp hw hdh had hah hau hap haw hup huw hpw
      hud huh hpd hph hwd hwh hψa hψu hψp hψw hψbd hψbh hyp0A
    refine ndProvA_exE (x := a) (fun χ hχ ↦ ?_) (hasFreeA_bot a) hull ?_
    · rw [ctxMemA_cons_iff] at hχ
      rcases hχ with rfl | hχ'
      · exact fWFA_hasFree hah ha
      · rw [ctxMemA_cons_iff] at hχ'
        rcases hχ' with rfl | h0
        · simp only [gTmplCoreA, hasFreeA_all_zero]; exact Or.inl trivial
        · exact False.elim ((ctxMemA_zero_iff _).mp h0)
    · exact ndProvA_notE
        (ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) (ndProvA_andE1 hyp0A))
          (ndProvA_impE (ndProvA_impE (ndProvA_weaken_nil _
            (gT_clos_to_P_eq hd hu hp hw hdh had hau haw hup
            huw hud huh hpd hwd hψu hψp hψw hψh hψbd)) (ndProvA_andE2 (ndProvA_andE2 hyp0A)))
            (ndProvA_andE1 (ndProvA_andE2 hyp0A))))
        (ndProvA_impE (ndProvA_weaken_nil _ (gT_seed_to_B hd hw had hwd haw.symm hψw hψbd))
          (ndProvA_andE2 (ndProvA_andE2 hyp0A)))

private theorem gT_VN {Ax : PAM M → Prop} {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA Ax 0 (fImpA (fNegA (fEqA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fEqA h d))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [hasFreeA_neg, hasFreeA_eq_zero, ne_eq, hah, had, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_VM {Ax : PAM M → Prop} {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA Ax 0 (fImpA (gTmplMdhA d h) (fAllA a (fImpA (fWFA K a) (gTmplMdhA d h)))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · unfold gTmplMdhA
    split_ifs
    · exact hasFreeA_bot a
    · simp only [hasFreeA_mem_zero, ne_eq, had, hah, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem gT_template_of_notCore {Ax : PAM M → Prop} {K a d h ψ : PAM M}
    (had : a ≠ d) (hah : a ≠ h)
    (hnc : NDProvA Ax (fConsA (fWFA K h) 0) (fNegA (gTmplCoreA K a d h ψ))) :
    NDProvA Ax 0 (fImpA (fWFA K h) (gTemplateA K a d h ψ)) :=
  ndProvA_impI (ndProvA_notI (ndProvA_notE (weaken1A hnc)
    (ndProvA_impE (ndProvA_impE hyp0A (ndProvA_weaken_nil _ (gT_VN had hah)))
      (ndProvA_weaken_nil _ (gT_VM had hah)))))

private theorem gT_template_congr {Ax : PAM M → Prop} {K K' a d h φ ψ : PAM M}
    (hWa : NDProvA Ax 0 (fIffA (fWFA K a) (fWFA K' a)))
    (hWd : NDProvA Ax 0 (fIffA (fWFA K d) (fWFA K' d)))
    (hWh : NDProvA Ax 0 (fIffA (fWFA K h) (fWFA K' h)))
    (hφ : NDProvA Ax 0 (fIffA φ ψ)) :
    NDProvA Ax 0 (fIffA (gTemplateA K a d h φ) (gTemplateA K' a d h ψ)) := by
  have hB : NDProvA Ax 0 (fIffA (gTmplBA K a d φ) (gTmplBA K' a d ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr hφ (ndProvA_negCongr
      (ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr hφ
        (ndProvA_iffRefl Ax 0 _)))))))
  have hSub : NDProvA Ax 0 (fIffA (gTmplSubA K a d h) (gTmplSubA K' a d h)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))
  have hS : NDProvA Ax 0 (fIffA (gTmplSA K a d h φ) (gTmplSA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hWh (ndProvA_impCongr hSub hB))
  have hP : NDProvA Ax 0 (fIffA (gTmplPA K a d h φ) (gTmplPA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero d) (ndProvA_impCongr hWd (ndProvA_impCongr
      (ndProvA_allCongr (ctxFreshA_zero h) (ndProvA_impCongr hWh (ndProvA_impCongr hS
        (ndProvA_negCongr hφ))))
      (ndProvA_iffRefl Ax 0 _)))
  have hC : NDProvA Ax 0 (fIffA (gTmplCoreA K a d h φ) (gTmplCoreA K' a d h ψ)) :=
    ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_impCongr hP
      (ndProvA_negCongr hB)))
  exact ndProvA_negCongr (ndProvA_impCongr
    (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
      (ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))))
    (ndProvA_impCongr
      (ndProvA_impCongr (ndProvA_iffRefl Ax 0 _)
        (ndProvA_allCongr (ctxFreshA_zero a) (ndProvA_impCongr hWa (ndProvA_iffRefl Ax 0 _))))
      hC))

theorem relKA_shift (kS : StagesKitA M) {K K' : PAM M} (φ : PAM M)
    (h1 : freshVarA φ ≤ K) (h2 : freshVarA φ ≤ K') :
    NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA K φ) (relKA K' φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ K'₀ : PAM M, freshVarA φ₀ ≤ K₀ → freshVarA φ₀ ≤ K'₀ →
      NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA K₀ φ₀) (relKA K'₀ φ₀))) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        freshVarA (xs 0) ≤ xs 1 → freshVarA (xs 0) ≤ xs 2 →
        NDProvA (ZFAxA (M := M)) 0 (fIffA (relKA (xs 1) (xs 0)) (relKA (xs 2) (xs 0)))) :=
      paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
        (paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 2))
          (paDef_ndProvA paDef_zfAxA (paFun_const 0)
            (paFun_fIffA (paFun_relKA (paFun_proj 1) (paFun_proj 0))
              (paFun_relKA (paFun_proj 2) (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun K'₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ K'₀ h1₀ h2₀ ↦ ?_) φ K K' h1 h2
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz), relKA_of_fTag_le_three (Or.inl hz)]
    exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_eq, relKA_eq]; exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_mem, relKA_mem]; exact ndProvA_iffRefl _ 0 _
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _)))),
        relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
    exact ndProvA_iffRefl _ 0 _
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at h1₀ h2₀
    rw [h, relKA_imp, relKA_imp]
    exact ndProvA_impCongr (ih _ hlt₁ K₀ K'₀ h1₀.1 h2₀.1) (ih _ hlt₂ K₀ K'₀ h1₀.2 h2₀.2)
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at h1₀ h2₀
    rw [h, relKA_all, relKA_all]
    exact ndProvA_allCongr (ctxFreshA_zero _)
      (ndProvA_impCongr (kS.shift 0 K₀ K'₀ (fArg1A c) h1₀.1 h2₀.1)
        (ih _ hlt₂ K₀ K'₀ h1₀.2 h2₀.2))

/-- **The `fWFA`-relativized `G_B2` axiom is provable inside `PAM M`** (given `fWFA K h`). -/
theorem gT_template_provableA (kS : StagesKitA M) (hH : HullWFStmtA M)
    (K a d h φ : PAM M) (had : a ≠ d) (hah : a ≠ h) (hK : max a (max d h) + 8 ≤ K)
    (hφ : ∀ v : PAM M, a ≤ v → v < K → hasFreeA v φ = 0) :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K h) (gTemplateA K a d h φ)) := by
  let m := max a (max d h)
  have hmA : a ≤ m := le_max_left _ _
  have hmD : d ≤ m := le_trans (le_max_left d h) (le_max_right _ _)
  have hmH : h ≤ m := le_trans (le_max_right d h) (le_max_right _ _)
  let B := max (freshVarA φ) K
  have hBφ : freshVarA φ ≤ B := le_max_left _ _
  have hKB : K ≤ B := le_max_right _ _
  let ψ := freshAlphaA B φ
  have hφψ : NDProvA (ZFAxA (M := M)) 0 (fIffA φ ψ) :=
    ndProvA_freshAlpha paDef_zfAxA 0 B φ hBφ
  have huse : ∀ v : PAM M, a ≤ v → v < K → usesVarA v ψ = 0 := fun v h1 h2 ↦ by
    rw [usesVarA_eq_bOrA_hasFreeA_hasBoundA, bOrA_zero_iff]
    refine ⟨?_, hasBoundA_freshAlphaA_lt (lt_of_lt_of_le h2 hKB)⟩
    rw [hasFreeA_freshAlphaA hBφ]
    exact hφ v h1 h2
  have hbnd : ∀ v : PAM M, v < K → hasBoundA v ψ = 0 := fun v hv ↦
    hasBoundA_freshAlphaA_lt (lt_of_lt_of_le hv hKB)
  let K' := max (freshVarA ψ) K
  have hKK' : K ≤ K' := le_max_right _ _
  have hψK' : freshVarA ψ ≤ K' := le_max_left _ _
  have haK : a < K :=
    lt_of_le_of_lt hmA (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have hdK : d < K :=
    lt_of_le_of_lt hmD (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have hhK : h < K :=
    lt_of_le_of_lt hmH (lt_of_lt_of_le (by simpa using pam_add_nat_lt_add m (by decide : 0 < 8)) hK)
  have haK' : a < K' := lt_of_lt_of_le haK hKK'
  have hdK' : d < K' := lt_of_lt_of_le hdK hKK'
  have hhK' : h < K' := lt_of_lt_of_le hhK hKK'
  have hcongr : NDProvA (ZFAxA (M := M)) 0
      (fIffA (gTemplateA K a d h φ) (gTemplateA K' a d h ψ)) :=
    gT_template_congr (kS.shift 0 K K' a haK haK') (kS.shift 0 K K' d hdK hdK')
      (kS.shift 0 K K' h hhK hhK') hφψ
  have hm_add_lt_K : ∀ j : ℕ, j < 8 → m + (j : PAM M) < K := fun j hj ↦
    lt_of_lt_of_le (pam_add_nat_lt_add m hj) (by simpa using hK)
  have hm_add_lt_K' : ∀ j : ℕ, j < 8 → m + (j : PAM M) < K' := fun j hj ↦
    lt_of_lt_of_le (hm_add_lt_K j hj) hKK'
  have hm1K : m + 1 < K := by simpa using hm_add_lt_K 1 (by decide)
  have hm2K : m + 2 < K := by simpa using hm_add_lt_K 2 (by decide)
  have hm3K : m + 3 < K := by simpa using hm_add_lt_K 3 (by decide)
  have hm4K : m + 4 < K := by simpa using hm_add_lt_K 4 (by decide)
  have hm1K' : m + 1 < K' := lt_of_lt_of_le hm1K hKK'
  have hm2K' : m + 2 < K' := lt_of_lt_of_le hm2K hKK'
  have hm3K' : m + 3 < K' := lt_of_lt_of_le hm3K hKK'
  have hm4K' : m + 4 < K' := lt_of_lt_of_le hm4K hKK'
  have ha_lt_m1 : a < m + 1 := lt_of_le_of_lt hmA (lt_succ_self_pam m)
  have ha_lt_m2 : a < m + 2 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have ha_lt_m3 : a < m + 3 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have ha_lt_m4 : a < m + 4 :=
    lt_of_le_of_lt hmA (by simpa using pam_add_nat_lt_add m (by decide : 0 < 4))
  have hd_lt_m1 : d < m + 1 := lt_of_le_of_lt hmD (lt_succ_self_pam m)
  have hd_lt_m2 : d < m + 2 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have hd_lt_m3 : d < m + 3 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have hd_lt_m4 : d < m + 4 :=
    lt_of_le_of_lt hmD (by simpa using pam_add_nat_lt_add m (by decide : 0 < 4))
  have hh_lt_m1 : h < m + 1 := lt_of_le_of_lt hmH (lt_succ_self_pam m)
  have hh_lt_m2 : h < m + 2 :=
    lt_of_le_of_lt hmH (by simpa using pam_add_nat_lt_add m (by decide : 0 < 2))
  have hh_lt_m3 : h < m + 3 :=
    lt_of_le_of_lt hmH (by simpa using pam_add_nat_lt_add m (by decide : 0 < 3))
  have hm1_lt_m2 : m + 1 < m + 2 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 2)
  have hm1_lt_m3 : m + 1 < m + 3 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 3)
  have hm1_lt_m4 : m + 1 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 1 < 4)
  have hm2_lt_m3 : m + 2 < m + 3 := by simpa using pam_add_nat_lt_add m (by decide : 2 < 3)
  have hm2_lt_m4 : m + 2 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 2 < 4)
  have hm3_lt_m4 : m + 3 < m + 4 := by simpa using pam_add_nat_lt_add m (by decide : 3 < 4)
  have hmain : NDProvA (ZFAxA (M := M)) 0 (fImpA (fWFA K' h) (gTemplateA K' a d h ψ)) := by
    by_cases hdh : d = h
    · subst hdh
      exact gT_template_of_notCore had hah (ndProvA_weaken_nil _
        (gT_core_neg_eq kS hH (K := K') (a := a) (d := d) (h := m + 4) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' haK' hdK' hm4K' hm1K' hm2K' hm3K'
          (ne_of_lt hd_lt_m4) had (ne_of_lt ha_lt_m4)
          (ne_of_lt ha_lt_m1) (ne_of_lt ha_lt_m2) (ne_of_lt ha_lt_m3)
          (ne_of_lt hm1_lt_m2) (ne_of_lt hm1_lt_m3) (ne_of_lt hm2_lt_m3)
          (ne_of_gt hd_lt_m1) (ne_of_lt hm1_lt_m4)
          (ne_of_gt hd_lt_m2) (ne_of_lt hm2_lt_m4)
          (ne_of_gt hd_lt_m3) (ne_of_lt hm3_lt_m4)
          (huse a le_rfl haK)
          (huse (m + 1) (le_of_lt ha_lt_m1) hm1K)
          (huse (m + 2) (le_of_lt ha_lt_m2) hm2K)
          (huse (m + 3) (le_of_lt ha_lt_m3) hm3K)
          (huse (m + 4) (le_of_lt ha_lt_m4) hm4K)
          (hbnd d hdK)))
    · exact gT_template_of_notCore had hah
        (gT_core_neg kS hH (K := K') (a := a) (d := d) (h := h) (u := m + 1) (p := m + 2)
          (w := m + 3) hψK' haK' hdK' hhK' hm1K' hm2K' hm3K'
          hdh had hah
          (ne_of_lt ha_lt_m1) (ne_of_lt ha_lt_m2) (ne_of_lt ha_lt_m3)
          (ne_of_lt hm1_lt_m2) (ne_of_lt hm1_lt_m3) (ne_of_lt hm2_lt_m3)
          (ne_of_gt hd_lt_m1) (ne_of_gt hh_lt_m1)
          (ne_of_gt hd_lt_m2) (ne_of_gt hh_lt_m2)
          (ne_of_gt hd_lt_m3) (ne_of_gt hh_lt_m3)
          (huse a le_rfl haK)
          (huse (m + 1) (le_of_lt ha_lt_m1) hm1K)
          (huse (m + 2) (le_of_lt ha_lt_m2) hm2K)
          (huse (m + 3) (le_of_lt ha_lt_m3) hm3K)
          (hbnd d hdK) (hbnd h hhK))
  exact ndProvA_impE (ndProvA_iffE2 (ndProvA_impCongr (kS.shift 0 K K' h hhK hhK') hcongr)) hmain

/-! ### The `C_NEQ + G_B2` gated axiom `G` reduces to the hull template (`d ↔ h`) -/

/-- Relativized `Sub(a, d, h) = ∀a.(M'(h, a) → M'(d, a))`. -/
noncomputable def nSubA (K a d h : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (fNegA (fMemA a h)) (fNegA (fMemA a d))))

/-- Relativized `S(a, d, h) = ∀d.(a → ¬∀d.(Sub → B))`. -/
noncomputable def nSA (K a d h ψ : PAM M) : PAM M :=
  fAllA d (fImpA (fWFA K d) (fImpA ψ (fNegA (fAllA d (fImpA (fWFA K d) (fImpA (nSubA K a d h)
    (gTmplBA K a h ψ)))))))

/-- Relativized `P(a, d, h) = ∀h.(S → M'(a, h))`. -/
noncomputable def nPA (K a d h ψ : PAM M) : PAM M :=
  fAllA h (fImpA (fWFA K h) (fImpA (nSA K a d h ψ) (fNegA (fMemA h a))))

/-- Relativized `Core(a, d, h) = ∀a.(B → ¬P)`. -/
noncomputable def nCoreA (K a d h ψ : PAM M) : PAM M :=
  fAllA a (fImpA (fWFA K a) (fImpA (gTmplBA K a h ψ) (fNegA (nPA K a d h ψ))))

/-- Relativized `VM(a, d, h) = M'(d, h) → ∀a. M'(d, h)`. -/
noncomputable def nVMA (K a d h : PAM M) : PAM M :=
  fImpA (fNegA (fMemA h d)) (fAllA a (fImpA (fWFA K a) (fNegA (fMemA h d))))

/-- Relativized `A34Q(a, d, h)`. -/
noncomputable def nA34A (K a d h : PAM M) : PAM M :=
  fImpA (fImpA (fAllA a (fImpA (fWFA K a) (fImpA (fNegA (fMemA h a)) (fNegA (fMemA d a)))))
    (fNegA (nSubA K a d h))) (fNegA (fEqA d h))

theorem cgbRelA_cAxGA (K a d h : PAM M) :
    cgbRelA K (cAxGA (PAM M) a d h) =
      fNegA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a)))) := by
  simp only [cAxGA, cVMQA, cA34QA, cCoreQA, cHPA, cHSA, cSubQA, cHBA, cgbRelA_cI_eq, cgbRelA_cQ,
    cgbRelA_cM, cgbRelA_cE, cgbRelA_cF]
  rfl

private theorem g_VMA {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (nVMA K a d h) := by
  unfold nVMA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI hyp1A))
  rw [ctxMemA_cons_iff] at hχ
  rcases hχ with rfl | h0
  · simp only [hasFreeA_neg, hasFreeA_mem_zero, ne_eq, hah, had, not_false_eq_true, and_self]
  · exact False.elim ((ctxMemA_zero_iff _).mp h0)

private theorem g_A34A {K a d h : PAM M} (had : a ≠ d) (hah : a ≠ h) :
    NDProvA (ZFAxA (M := M)) 0 (nA34A K a d h) := by
  unfold nA34A
  refine ndProvA_impI (ndProvA_impI ?_)
  have hfr : CtxFreshA a (fConsA (fEqA d h) (fConsA (fImpA (fAllA a (fImpA (fWFA K a)
      (fImpA (fNegA (fMemA h a)) (fNegA (fMemA d a))))) (fNegA (nSubA K a d h))) 0)) := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | hχ'
    · simp only [hasFreeA_eq_zero, ne_eq, had, hah, not_false_eq_true, and_self]
    · rw [ctxMemA_cons_iff] at hχ'
      rcases hχ' with rfl | h0
      · rw [hasFreeA_imp_zero, hasFreeA_neg, nSubA, hasFreeA_all_zero, hasFreeA_all_zero]
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  refine ndProvA_notE (ndProvA_impE hyp1A (ndProvA_allI hfr (ndProvA_impI (ndProvA_impI
    (ndProvA_impI ?_))))) (ndProvA_allI hfr (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · exact ndProvA_notE hyp1A
      (ndProvA_impE (ndProvA_impE (ndProvA_eqMemL _ _ d h a) hyp3A) hyp0A)
  · exact ndProvA_notE hyp1A
      (ndProvA_impE (ndProvA_impE (ndProvA_eqMemR _ _ d h a) hyp3A) hyp0A)

private theorem g_subA {K a d h : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nSubA K a d h) (gTmplSubA K a h d)) := by
  unfold gTmplSubA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_byContra ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nSubA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA _ hyp3A) hyp2A) hyp0A) hyp1A

private theorem g_sOldA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTmplSA K a h d ψ)
      (fAllA d (fImpA (fWFA K d) (fImpA (nSubA K a d h) (gTmplBA K a h ψ))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [gTmplSA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp1A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_subA) hyp0A)

private theorem g_sNewA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nSA K a d h ψ)
      (fAllA d (fImpA (fWFA K d) (fImpA (gTmplSA K a h d ψ) (fNegA ψ))))) := by
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nSA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA _ hyp3A) hyp2A) hyp0A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_sOldA) hyp1A)

private theorem g_PA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (gTmplPA K a h d ψ) (nPA K a d h ψ)) := by
  unfold nPA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_) (ndProvA_impI (ndProvA_impI ?_)))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [gTmplPA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp1A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_sNewA) hyp0A)

private theorem g_coreA {K a d h ψ : PAM M} :
    NDProvA (ZFAxA (M := M)) 0 (fImpA (nCoreA K a d h ψ) (gTmplCoreA K a h d ψ)) := by
  unfold gTmplCoreA
  refine ndProvA_impI (ndProvA_allI (fun χ hχ ↦ ?_)
    (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))))
  · rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · rw [nCoreA, hasFreeA_all_zero]; exact Or.inl rfl
    · exact False.elim ((ctxMemA_zero_iff _).mp h0)
  · exact ndProvA_notE (ndProvA_impE (ndProvA_impE
      (ndProvA_allE_same_any paDef_zfAxA _ hyp3A) hyp2A) hyp0A)
      (ndProvA_impE (ndProvA_weaken_nil _ g_PA) hyp1A)

private theorem g_notCore_of_templateA {Γ X Y C : PAM M}
    (t : NDProvA (ZFAxA (M := M)) Γ (fNegA (fImpA X (fImpA Y C)))) :
    NDProvA (ZFAxA (M := M)) Γ (fNegA C) :=
  ndProvA_notI (ndProvA_notE (weaken1A t) (ndProvA_impI (ndProvA_impI hyp2A)))

/-- The `fWFA`-relativized gated axiom `G` (under `fWFA K d`, discharged by `axWrapA`). -/
theorem gAx_of_hullA (kS : StagesKitA M) (hH : HullWFStmtA M) (K a d h : PAM M)
    (had : a ≠ d) (hah : a ≠ h) (hK : max a (max d h) + 8 ≤ K)
    (hcG : cAxGA (PAM M) a d h ≤ K) (S : PAM M)
    (hS : ∀ v : PAM M, hasFreeA v (cgbDecA (cAxGA (PAM M) a d h)) = 1 → fListHasA v S = 1) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) (cgbRelA K (cAxGA (PAM M) a d h)) := by
  have h8 : max a (max d h) < max a (max d h) + 8 := by
    simpa using pam_add_nat_lt_add (max a (max d h)) (by decide : 0 < 8)
  have hd : d < K :=
    lt_of_le_of_lt (le_trans (le_max_left d h) (le_max_right _ _)) (lt_of_lt_of_le h8 hK)
  have haK : a < K := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h8 hK)
  have hK' : max a (max h d) + 8 ≤ K := by rw [max_comm h d]; exact hK
  have hprov := gT_template_provableA kS hH K a h d (cgbRelA K a) hah had hK' (fun v hav hvK ↦ by
    rw [cgbRelA_hasFree (le_of_lt haK) hvK]
    exact hasFreeA_eq_zero_of_ge (le_trans (freshVarA_cgbDecA_le a) hav))
  refine axWrapA kS (vs := fConsA d 0) hcG (fun v hv ↦ ?_) hS ?_
  · simp only [fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    rcases hv with rfl
    exact hd
  · rw [wfMapA_cons, wfMapA_zero, cgbRelA_cAxGA]
    have hc : NDProvA (ZFAxA (M := M))
        (fConsA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a))))
          (fConsA (fWFA K d) 0)) (nCoreA K a d h (cgbRelA K a)) :=
      ndProvA_impE (ndProvA_impE hyp0A (ndProvA_weaken_nil _ (g_VMA had hah)))
        (ndProvA_weaken_nil _ (g_A34A had hah))
    have ht : NDProvA (ZFAxA (M := M))
        (fConsA (fImpA (nVMA K a d h) (fImpA (nA34A K a d h) (nCoreA K a d h (cgbRelA K a))))
          (fConsA (fWFA K d) 0)) (gTemplateA K a h d (cgbRelA K a)) :=
      ndProvA_impE (ndProvA_weaken_nil _ hprov) hyp1A
    unfold gTemplateA at ht
    exact ndProvA_notI (ndProvA_notE (g_notCore_of_templateA ht)
      (ndProvA_impE (ndProvA_weaken_nil _ g_coreA) hc))

end GTemplate

end OpenTuring.Theory.ZF.ORear.Internal
