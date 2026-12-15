/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.FormulaInterpretation

public import OpenTuring.ClassicalProof.MembershipTemplates

/-! Lift ZF derivations and instantiate the bisimulation interpretation. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM

section MZFToNDProvA

variable {M : Type} [PAStructure M] [PAModel M]

theorem ndProvA_b1 (Ax : PAM M → Prop) (Γ φ ψ χ : PAM M) :
    NDProvA Ax Γ (fImpA (fImpA φ ψ) (fImpA (fImpA ψ χ) (fImpA φ χ))) :=
  ndProvA_impI (ndProvA_impI (ndProvA_impI
    (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _)))
      (ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ _))))
        (ndProvA_hyp (ctxMemA_head _ _))))))

theorem ndProvA_b2 (Ax : PAM M → Prop) (Γ φ : PAM M) :
    NDProvA Ax Γ (fImpA (fImpA (fNegA φ) φ) φ) := by
  refine ndProvA_impI (ndProvA_impE (ndProvA_dne Ax _ φ) (ndProvA_impI ?_))
  have h1 : NDProvA Ax (fConsA (fNegA φ) (fConsA (fImpA (fNegA φ) φ) Γ)) φ :=
    ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _))) (ndProvA_hyp (ctxMemA_head _ _))
  exact ndProvA_impE (ndProvA_hyp (ctxMemA_head _ _)) h1

theorem ndProvA_b3 (Ax : PAM M → Prop) (Γ φ ψ : PAM M) :
    NDProvA Ax Γ (fImpA φ (fImpA (fNegA φ) ψ)) :=
  ndProvA_impI (ndProvA_impI
    (ndProvA_impE (ndProvA_efq Ax _ ψ)
      (ndProvA_impE (ndProvA_hyp (ctxMemA_head _ _)) (ndProvA_hyp (ctxMemA_tail
        (ctxMemA_head _ _))))))

theorem ndProvA_vacQuant_free' (Ax : PAM M → Prop) (Γ : PAM M) {x φ : PAM M}
    (hf : hasFreeA x φ = 0) : NDProvA Ax Γ (fImpA φ (fAllA x φ)) :=
  ndProvA_weaken_nil Γ (ndProvA_impI (ndProvA_allI
    ((ctxFreshA_cons_iff x φ 0).mpr ⟨hf, ctxFreshA_zero x⟩)
    (ndProvA_hyp (ctxMemA_head φ 0))))

theorem ndProvA_allE_same_any' (Ax : PAM M → Prop) (hAx : PADef1 Ax) {Γ : PAM M}
    (x : PAM M) {φ : PAM M} (hd : NDProvA Ax Γ (fAllA x φ)) : NDProvA Ax Γ φ := by
  let B := freshVarA φ + x + 1
  have hB : freshVarA φ ≤ B := le_trans (le_add_right_pam _ x) (le_of_lt (lt_succ_self_pam _))
  have hxB : x < B := lt_of_le_of_lt (by simpa [add_comm] using le_add_right_pam x (freshVarA φ))
    (lt_succ_self_pam _)
  have hiff := ndProvA_freshAlpha hAx Γ B φ hB
  have hallCongr : NDProvA Ax Γ (fIffA (fAllA x φ) (fAllA x (freshAlphaA B φ))) :=
    ndProvA_weaken_nil Γ (ndProvA_allCongr (ctxFreshA_zero x) (ndProvA_freshAlpha hAx 0 B φ hB))
  have h1 : NDProvA Ax Γ (fAllA x (freshAlphaA B φ)) :=
    ndProvA_impE (ndProvA_iffE1 hallCongr) hd
  have hbx : hasBoundA x (freshAlphaA B φ) = 0 := hasBoundA_freshAlphaA_lt hxB
  have h2 := ndProvA_allE hbx hbx h1
  rw [substA_self] at h2
  exact ndProvA_impE (ndProvA_iffE2 hiff) h2

theorem ndProvA_allSwap (Ax : PAM M → Prop) (hAx : PADef1 Ax) (Γ x y φ : PAM M) :
    NDProvA Ax Γ (fImpA (fAllA x (fAllA y φ)) (fAllA y (fAllA x φ))) := by
  refine ndProvA_weaken_nil Γ (ndProvA_impI ?_)
  have h1 : NDProvA Ax (fConsA (fAllA x (fAllA y φ)) 0) φ :=
    ndProvA_allE_same_any' Ax hAx y
      (ndProvA_allE_same_any' Ax hAx x (ndProvA_hyp (ctxMemA_head _ 0)))
  have hfx : hasFreeA x (fAllA x (fAllA y φ)) = 0 := by
    simp [hasFreeA_all, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA]
  have hfy : hasFreeA y (fAllA x (fAllA y φ)) = 0 := by
    simp [hasFreeA_all, (bEqA_eq_one_iff y y).mpr rfl, bNotA, bAndA]
  refine ndProvA_allI ((ctxFreshA_cons_iff y _ 0).mpr ⟨hfy, ctxFreshA_zero y⟩) ?_
  exact ndProvA_allI ((ctxFreshA_cons_iff x _ 0).mpr ⟨hfx, ctxFreshA_zero x⟩) h1

theorem ndProvA_b6c (Ax : PAM M → Prop) (hAx : PADef1 Ax) (Γ x φ : PAM M) :
    NDProvA Ax Γ (fImpA (fExA x (fAllA x φ)) φ) := by
  refine ndProvA_impI ?_
  have hfx : hasFreeA x (fNegA (fAllA x φ)) = 0 := by
    simp [fNegA, hasFreeA_all, (bEqA_eq_one_iff x x).mpr rfl, bNotA, bAndA, bOrA]
  have hnall : NDProvA Ax (fConsA (fExA x (fAllA x φ)) Γ) (fNegA (fNegA (fAllA x φ))) := by
    refine ndProvA_impI ?_
    have hall : NDProvA Ax (fConsA (fNegA (fAllA x φ)) (fConsA (fExA x (fAllA x φ)) Γ))
        (fAllA x (fNegA (fAllA x φ))) :=
      ndProvA_impE (ndProvA_vacQuant_free' Ax _ hfx) (ndProvA_hyp (ctxMemA_head _ _))
    exact ndProvA_impE (ndProvA_hyp (ctxMemA_tail (ctxMemA_head _ _))) hall
  exact ndProvA_allE_same_any' Ax hAx x (ndProvA_impE (ndProvA_dne Ax _ _) hnall)

theorem ndProvA_b7 (Ax : PAM M → Prop) (Γ x y : PAM M) :
    NDProvA Ax Γ (fExA x (fEqA x y)) := by
  have h := ndProvA_exI (Ax := Ax) (Γ := Γ) (x := x) (y := y) (φ := fEqA x y)
    (hasBoundA_eq x x y) (hasBoundA_eq y x y)
  have hs : substA x y (fEqA x y) = fEqA y y := by
    by_cases hyx : y = x <;> simp [substA_eq, hyx]
  rw [hs] at h
  exact h (ndProvA_eqRefl Ax Γ y)

/-- Internal syntactic interpretation of any `MZFProvable` trace into `NDProvA Ax`. -/
theorem mzfProvable_interp_to_ndProvA {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (I : FOInterpCode M)
    (hEq_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (I.EqF a b) = 0)
    (hMem_free : ∀ v a b : PAM M, v ≠ a → v ≠ b → hasFreeA v (I.MemF a b) = 0)
    (hEq_refl : ∀ x : PAM M, NDProvA Ax 0 (I.EqF x x))
    (hEq_b7 : ∀ x y : PAM M, NDProvA Ax 0 (fExA x (I.EqF x y)))
    (hEq_trans : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.EqF x z) (I.EqF y z))))
    (hMem_congrL : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.MemF x z) (I.MemF y z))))
    (hMem_congrR : ∀ x y z : PAM M,
      NDProvA Ax 0 (fImpA (I.EqF x y) (fImpA (I.MemF z x) (I.MemF z y))))
    (hExt : NDProvA Ax 0 (I.interpA (foAxExtA M)))
    (hRep : ∀ φ : PAM M, noPredA φ = 1 → NDProvA Ax 0 (I.interpA (foAxRepA φ)))
    (hPow : NDProvA Ax 0 (I.interpA (foAxPowA M)))
    (hUni : NDProvA Ax 0 (I.interpA (foAxUniA M)))
    (hInf : NDProvA Ax 0 (I.interpA (foAxInfA M)))
    {n c d : PAM M} (ht : ∀ i ≤ n, MIsZFStep c d i (mBeta c d i)) :
    ∀ i ≤ n, NDProvA Ax 0 (I.interpA (decodeZFA (mBeta c d i))) := by
  have hdef : PADef1 (fun i₀ : PAM M ↦
      i₀ ≤ n → NDProvA Ax 0 (I.interpA (decodeZFA (mBeta c d i₀)))) :=
    paDef_imp (paDef_le (paFun_proj 0) (paFun_const n))
      (paDef_ndProvA hAx (paFun_const 0)
        (I.paFun_interpA (paFun_decodeZFA (paFun_mBeta (paFun_const c) (paFun_const d)
          (paFun_proj 0)))))
  refine strong_ind1 hdef (fun i ih hi ↦ ?_)
  rcases ht i hi with hax | ⟨φ, χ, j₁, j₂, hj₁, hj₂, hb₁, hb₂, heq⟩ | ⟨x, φ, j, hj, hb, heq⟩
  · rcases hax with hw | ⟨φ, ψ, χ, hw⟩ | ⟨φ, hw⟩ | ⟨φ, ψ, hw⟩ | ⟨x, φ, ψ, hw⟩ |
        ⟨x, y, z, hxz, hzy, hw⟩ | ⟨x, y, φ, hw⟩ | ⟨x, φ, hw⟩ | ⟨x, y, hw⟩ |
        ⟨x, y, z, hw⟩ | ⟨x, y, z, hw⟩ | ⟨x, y, z, hw⟩ |
        hw | ⟨φ, hw⟩ | hw | hw | hw
    · rw [hw]; simpa using hEq_refl 0
    · rw [hw]; simp only [mAxB1, decodeZFA_mZfImp, I.interpA_imp]; exact ndProvA_b1 Ax 0 _ _ _
    · rw [hw]; simp only [mAxB2, decodeZFA_mZfImp, decodeZFA_mZfNot, I.interpA_imp, I.interpA_neg]
      exact ndProvA_b2 Ax 0 _
    · rw [hw]; simp only [mAxB3, decodeZFA_mZfImp, decodeZFA_mZfNot, I.interpA_imp, I.interpA_neg]
      exact ndProvA_b3 Ax 0 _ _
    · rw [hw]; simp only [mAxB4, decodeZFA_mZfImp, decodeZFA_mZfAll, I.interpA_imp, I.interpA_all]
      exact ndProvA_allDist Ax 0 _ _ _
    · rw [hw]; simp only [mAxB6a, decodeZFA_mZfAnd, decodeZFA_mZfImp, decodeZFA_mZfAll,
        decodeZFA_mZfEq, decodeZFA_mZfMem, I.interpA_and, I.interpA_imp, I.interpA_all,
        I.interpA_eq, I.interpA_mem]
      exact ndProvA_andI
        (ndProvA_vacQuant_free' Ax 0 (hEq_free z x y hxz.symm hzy))
        (ndProvA_vacQuant_free' Ax 0 (hMem_free z x y hxz.symm hzy))
    · rw [hw]; simp only [mAxB6b, decodeZFA_mZfImp, decodeZFA_mZfAll, I.interpA_imp, I.interpA_all]
      exact ndProvA_allSwap Ax hAx 0 x y _
    · rw [hw]; simp only [mAxB6c, decodeZFA_mZfImp, decodeZFA_mZfEx, decodeZFA_mZfAll,
        I.interpA_imp, I.interpA_ex, I.interpA_all]
      exact ndProvA_b6c Ax hAx 0 x _
    · rw [hw]; simp only [mAxB7, decodeZFA_mZfEx, decodeZFA_mZfEq, I.interpA_ex, I.interpA_eq]
      exact hEq_b7 x y
    · rw [hw]; simp only [mAxB8a, decodeZFA_mZfImp, decodeZFA_mZfEq, I.interpA_imp, I.interpA_eq]
      exact hEq_trans x y z
    · rw [hw]; simp only [mAxB8b, decodeZFA_mZfImp, decodeZFA_mZfEq, decodeZFA_mZfMem,
        I.interpA_imp, I.interpA_eq, I.interpA_mem]
      exact hMem_congrL x y z
    · rw [hw]; simp only [mAxB8c, decodeZFA_mZfImp, decodeZFA_mZfEq, decodeZFA_mZfMem,
        I.interpA_imp, I.interpA_eq, I.interpA_mem]
      exact hMem_congrR x y z
    · rw [hw]; simpa only [decodeZFA_mAxExt] using hExt
    · rw [hw]; simpa only [decodeZFA_mAxRep] using hRep (decodeZFA φ) (noPredA_decodeZFA φ)
    · rw [hw]; simpa only [decodeZFA_mAxPow] using hPow
    · rw [hw]; simpa only [decodeZFA_mAxUni] using hUni
    · rw [hw]; simpa only [decodeZFA_mAxInf] using hInf
  · have d1 := ih j₁ hj₁ (le_trans (le_of_lt hj₁) hi)
    have d2 := ih j₂ hj₂ (le_trans (le_of_lt hj₂) hi)
    rw [hb₁] at d1
    rw [hb₂, heq, decodeZFA_mZfImp, I.interpA_imp] at d2
    exact ndProvA_impE d2 d1
  · have d1 := ih j hj (le_trans (le_of_lt hj) hi)
    rw [hb] at d1
    rw [heq, decodeZFA_mZfAll, I.interpA_all]
    exact ndProvA_allI (ctxFreshA_zero x) d1

end MZFToNDProvA


section BisimFormulas

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def foEmptyA (e : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.empty fAllA fNegA fMemA e

noncomputable def foSubMA (a b : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.subset fAllA fImpA fMemA a b

noncomputable def foSingMA (w x : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.singleton fAllA fIffA fMemA fEqA w x

noncomputable def foPairMA (p x y : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.pair fAllA fIffA fOrA fMemA fEqA p x y

noncomputable def foKPairMA (p x y : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.kuratowskiPair fExA fAndA foSingMA foPairMA p x y

noncomputable def foMemSA (x y : PAM M) : PAM M :=
  OpenTuring.ClassicalProof.MembershipTemplates.singletonMembership fExA fAndA foSingMA fMemA x y

noncomputable def foPairInA (r a b : PAM M) : PAM M :=
  let q := max r (max a b) + 1
  fExA q (fAndA (foKPairMA q a b) (foMemSA q r))

noncomputable def foIsBisimVA (r a b u v : PAM M) : PAM M :=
  fAllA a (fAllA b (fImpA (foPairInA r a b)
    (fAndA
      (fAllA u (fImpA (foMemSA u a) (fExA v (fAndA (foMemSA v b) (foPairInA r u v)))))
      (fAllA v (fImpA (foMemSA v b) (fExA u (fAndA (foMemSA u a) (foPairInA r u v))))))))

noncomputable def foIsBisimA (r : PAM M) : PAM M :=
  foIsBisimVA r (r + 1) (r + 2) (r + 3) (r + 4)

noncomputable def foBisimA (x y : PAM M) : PAM M :=
  let r := max x y + 1
  fExA r (fAndA (foIsBisimA r) (foPairInA r x y))

noncomputable def foMemQA (x y : PAM M) : PAM M :=
  let u := max x y + 1
  fExA u (fAndA (foMemSA u y) (foBisimA x u))

theorem paFun_foEmptyA {k : ℕ} {fe : (Fin k → PAM M) → PAM M} (he : PAFunN k fe) :
    PAFunN k (fun xs ↦ foEmptyA (fe xs)) :=
  paFun_fAllA (paFun_add he (paFun_const 1))
    (paFun_fNegA (paFun_fMemA (paFun_add he (paFun_const 1)) he))

theorem paFun_foSubMA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ foSubMA (fa xs) (fb xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fa xs) (fb xs) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max ha hb) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fImpA (paFun_fMemA hz ha) (paFun_fMemA hz hb))

theorem paFun_foSingMA {k : ℕ} {fw fx : (Fin k → PAM M) → PAM M}
    (hw : PAFunN k fw) (hx : PAFunN k fx) :
    PAFunN k (fun xs ↦ foSingMA (fw xs) (fx xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fw xs) (fx xs) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max hw hx) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fIffA (paFun_fMemA hz hw) (paFun_fEqA hz hx))

theorem paFun_foPairMA {k : ℕ} {fp fx fy : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foPairMA (fp xs) (fx xs) (fy xs)) := by
  let fz := fun xs : Fin k → PAM M ↦ max (fp xs) (max (fx xs) (fy xs)) + 1
  have hz : PAFunN k fz := paFun_add (paFun_max hp (paFun_max hx hy)) (paFun_const 1)
  exact paFun_fAllA hz (paFun_fIffA (paFun_fMemA hz hp)
    (paFun_fOrA (paFun_fEqA hz hx) (paFun_fEqA hz hy)))

theorem paFun_foKPairMA {k : ℕ} {fp fx fy : (Fin k → PAM M) → PAM M}
    (hp : PAFunN k fp) (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foKPairMA (fp xs) (fx xs) (fy xs)) := by
  let fa := fun xs : Fin k → PAM M ↦ max (fp xs) (max (fx xs) (fy xs)) + 1
  let fb := fun xs : Fin k → PAM M ↦ fa xs + 1
  have ha : PAFunN k fa := paFun_add (paFun_max hp (paFun_max hx hy)) (paFun_const 1)
  have hb : PAFunN k fb := paFun_add ha (paFun_const 1)
  exact paFun_fExA ha (paFun_fExA hb
    (paFun_fAndA (paFun_foSingMA ha hx)
      (paFun_fAndA (paFun_foPairMA hb hx hy) (paFun_foPairMA hp ha hb))))

theorem paFun_foMemSA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foMemSA (fx xs) (fy xs)) := by
  let fw := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hw : PAFunN k fw := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hw (paFun_fAndA (paFun_foSingMA hw hx) (paFun_fMemA hw hy))

theorem paFun_foPairInA {k : ℕ} {fr fa fb : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ foPairInA (fr xs) (fa xs) (fb xs)) := by
  let fq := fun xs : Fin k → PAM M ↦ max (fr xs) (max (fa xs) (fb xs)) + 1
  have hq : PAFunN k fq := paFun_add (paFun_max hr (paFun_max ha hb)) (paFun_const 1)
  exact paFun_fExA hq (paFun_fAndA (paFun_foKPairMA hq ha hb) (paFun_foMemSA hq hr))

theorem paFun_foIsBisimVA {k : ℕ} {fr fa fb fu fv : (Fin k → PAM M) → PAM M}
    (hr : PAFunN k fr) (ha : PAFunN k fa) (hb : PAFunN k fb)
    (hu : PAFunN k fu) (hv : PAFunN k fv) :
    PAFunN k (fun xs ↦ foIsBisimVA (fr xs) (fa xs) (fb xs) (fu xs) (fv xs)) :=
  paFun_fAllA ha (paFun_fAllA hb (paFun_fImpA (paFun_foPairInA hr ha hb)
    (paFun_fAndA
      (paFun_fAllA hu (paFun_fImpA (paFun_foMemSA hu ha)
        (paFun_fExA hv (paFun_fAndA (paFun_foMemSA hv hb) (paFun_foPairInA hr hu hv)))))
      (paFun_fAllA hv (paFun_fImpA (paFun_foMemSA hv hb)
        (paFun_fExA hu (paFun_fAndA (paFun_foMemSA hu ha) (paFun_foPairInA hr hu hv))))))))

theorem paFun_foIsBisimA {k : ℕ} {fr : (Fin k → PAM M) → PAM M} (hr : PAFunN k fr) :
    PAFunN k (fun xs ↦ foIsBisimA (fr xs)) :=
  paFun_foIsBisimVA hr (paFun_add hr (paFun_const 1)) (paFun_add hr (paFun_const 2))
    (paFun_add hr (paFun_const 3)) (paFun_add hr (paFun_const 4))

theorem paFun_foBisimA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foBisimA (fx xs) (fy xs)) := by
  let fr := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hr : PAFunN k fr := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hr (paFun_fAndA (paFun_foIsBisimA hr) (paFun_foPairInA hr hx hy))

theorem paFun_foMemQA {k : ℕ} {fx fy : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (hy : PAFunN k fy) :
    PAFunN k (fun xs ↦ foMemQA (fx xs) (fy xs)) := by
  let fu := fun xs : Fin k → PAM M ↦ max (fx xs) (fy xs) + 1
  have hu : PAFunN k fu := paFun_add (paFun_max hx hy) (paFun_const 1)
  exact paFun_fExA hu (paFun_fAndA (paFun_foMemSA hu hy) (paFun_foBisimA hx hu))

/-- `FOInterpCode` for `(foBisimA, foMemQA)`. -/
noncomputable def foBisimInterp (M : Type) [PAStructure M] [PAModel M] : FOInterpCode M where
  EqF := foBisimA
  MemF := foMemQA
  paFun_eq := paFun_foBisimA (paFun_proj 0) (paFun_proj 1)
  paFun_mem := paFun_foMemQA (paFun_proj 0) (paFun_proj 1)

private theorem bOrA_bit_zero_right_pam {a : PAM M} (ha : a = 0 ∨ a = 1) : bOrA a 0 = a := by
  rcases ha with rfl | rfl <;> simp [bOrA, one_ne_zero_pam]

private theorem bEqA_bit_pam (a b : PAM M) : bEqA a b = 0 ∨ bEqA a b = 1 := by
  unfold bEqA; split_ifs <;> simp

private theorem bOrA_bit_pam {a b : PAM M} : bOrA a b = 0 ∨ bOrA a b = 1 := by
  unfold bOrA; split_ifs <;> simp

private theorem hasFreeA_eq_of_ne_zero_iff {v φ rhs : PAM M}
    (hr : rhs = 0 ∨ rhs = 1) (h : hasFreeA v φ ≠ 0 ↔ rhs ≠ 0) :
    hasFreeA v φ = rhs := by
  rcases hasFreeA_bit v φ with h0 | h1 <;> rcases hr with r0 | r1
  · rw [h0, r0]
  · exfalso; have := h.mpr (by rw [r1]; exact one_ne_zero_pam); exact this h0
  · exfalso; have := h.mp (by rw [h1]; exact one_ne_zero_pam); exact this r0
  · rw [h1, r1]

@[local simp] private theorem hasFreeA_neg (v φ : PAM M) : hasFreeA v (fNegA φ) = hasFreeA v φ := by
  simp only [fNegA, hasFreeA_imp, hasFreeA_bot]
  exact bOrA_bit_zero_right_pam (hasFreeA_bit v φ)

@[simp] theorem hasFreeA_or (v φ ψ : PAM M) :
    hasFreeA v (fOrA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  simp [fOrA]

@[simp] theorem hasFreeA_and (v φ ψ : PAM M) :
    hasFreeA v (fAndA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  simp [fAndA]

@[simp] theorem hasFreeA_iff (v φ ψ : PAM M) :
    hasFreeA v (fIffA φ ψ) = bOrA (hasFreeA v φ) (hasFreeA v ψ) := by
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp [fIffA]
  tauto

@[simp] theorem hasFreeA_ex (v x φ : PAM M) :
    hasFreeA v (fExA x φ) = bAndA (bNotA (bEqA v x)) (hasFreeA v φ) := by
  simp [fExA]

@[simp] theorem hasFreeA_foEmptyA (v e : PAM M) : hasFreeA v (foEmptyA e) = bEqA v e := by
  have hne : e + 1 ≠ e := ne_of_gt (lt_succ_self_pam e)
  refine hasFreeA_eq_of_ne_zero_iff (bEqA_bit_pam v e) ?_
  simp only [foEmptyA, hasFreeA_all, hasFreeA_neg, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun he ↦ ⟨fun hc ↦ hne (hc.symm.trans he), Or.inr he⟩⟩

@[simp] theorem hasFreeA_foSubMA (v a b : PAM M) :
    hasFreeA v (foSubMA a b) = bOrA (bEqA v a) (bEqA v b) := by
  dsimp only [foSubMA]
  set z := max a b + 1
  have hza : z ≠ a := ne_of_gt (lt_of_le_of_lt (le_max_left a b) (lt_succ_self_pam _))
  have hzb : z ≠ b := ne_of_gt (lt_of_le_of_lt (le_max_right a b) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_imp, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hz; exact Or.inl h; exact absurd h hz; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hza hv.symm; exact hzb hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foSingMA (v w x : PAM M) :
    hasFreeA v (foSingMA w x) = bOrA (bEqA v w) (bEqA v x) := by
  dsimp only [foSingMA]
  set z := max w x + 1
  have hzw : z ≠ w := ne_of_gt (lt_of_le_of_lt (le_max_left w x) (lt_succ_self_pam _))
  have hzx : z ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_right w x) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_iff, hasFreeA_mem, hasFreeA_eq,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hz; exact Or.inl h; exact absurd h hz; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hzw hv.symm; exact hzx hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foPairMA (v p x y : PAM M) :
    hasFreeA v (foPairMA p x y) = bOrA (bEqA v p) (bOrA (bEqA v x) (bEqA v y)) := by
  dsimp only [foPairMA]
  set z := max p (max x y) + 1
  have hzp : z ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hzx : z ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hzy : z ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_all, hasFreeA_iff, hasFreeA_mem, hasFreeA_or, hasFreeA_eq,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hz, h⟩
    rcases h with (h | h) | ((h | h) | (h | h)) <;>
      first | exact absurd h hz | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hzp hv.symm; exact hzx hv.symm; exact hzy hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

@[simp] theorem hasFreeA_foKPairMA (v p x y : PAM M) :
    hasFreeA v (foKPairMA p x y) = bOrA (bEqA v p) (bOrA (bEqA v x) (bEqA v y)) := by
  dsimp only [foKPairMA]
  set a := max p (max x y) + 1
  set b := a + 1
  have hap : a ≠ p := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hax : a ≠ x :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hay : a ≠ y :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hbp : b ≠ p :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hbx : b ≠ x :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  have hby : b ≠ y :=
    ne_of_gt (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
    (lt_succ_self_pam _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foSingMA, hasFreeA_foPairMA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    rcases h with (h | h) | ((h | (h | h)) | (h | (h | h))) <;>
      first
      | exact absurd h ha
      | exact absurd h hb
      | exact Or.inl h
      | exact Or.inr (Or.inl h)
      | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hap hv.symm; exact hax hv.symm; exact hay hv.symm]
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hbp hv.symm; exact hbx hv.symm; exact hby hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))

@[simp] theorem hasFreeA_foMemSA (v x y : PAM M) :
    hasFreeA v (foMemSA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foMemSA]
  set w := max x y + 1
  have hwx : w ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have hwy : w ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foSingMA, hasFreeA_mem,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hw,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hw; exact Or.inl h; exact absurd h hw; exact Or.inr h]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hwx hv.symm; exact hwy hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl)]

@[simp] theorem hasFreeA_foPairInA (v r a b : PAM M) :
    hasFreeA v (foPairInA r a b) = bOrA (bEqA v r) (bOrA (bEqA v a) (bEqA v b)) := by
  dsimp only [foPairInA]
  set q := max r (max a b) + 1
  have hqr : q ≠ r := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (lt_succ_self_pam _))
  have hqa : q ≠ a :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  have hqb : q ≠ b :=
    ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foKPairMA, hasFreeA_foMemSA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hq, h⟩
    rcases h with (h | (h | h)) | (h | h) <;>
      first | exact absurd h hq | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl | rfl <;>
        [exact hqr hv.symm; exact hqa hv.symm; exact hqb hv.symm]
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))

theorem hasFreeA_foIsBisimVA (v r a b c d : PAM M)
    (hra : r ≠ a) (hrb : r ≠ b) (hrc : r ≠ c) (hrd : r ≠ d) :
    hasFreeA v (foIsBisimVA r a b c d) = bEqA v r := by
  refine hasFreeA_eq_of_ne_zero_iff (bEqA_bit_pam v r) ?_
  simp only [foIsBisimVA, hasFreeA_all, hasFreeA_imp, hasFreeA_and, hasFreeA_ex,
    hasFreeA_foPairInA, hasFreeA_foMemSA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    rcases h with (h | (h | h)) | (⟨hc, h⟩ | ⟨hd, h⟩)
    · exact h
    · exact absurd h ha
    · exact absurd h hb
    · rcases h with (h | h) | ⟨hd, (h | h) | (h | (h | h))⟩ <;>
        first
        | exact absurd h hc
        | exact absurd h ha
        | exact absurd h hd
        | exact absurd h hb
        | exact h
    · rcases h with (h | h) | ⟨hc, (h | h) | (h | (h | h))⟩ <;>
        first
        | exact absurd h hd
        | exact absurd h hb
        | exact absurd h hc
        | exact absurd h ha
        | exact h
  · rintro rfl
    exact ⟨hra, hrb, Or.inl (Or.inl rfl)⟩

@[simp] theorem hasFreeA_foIsBisimA (v r : PAM M) :
    hasFreeA v (foIsBisimA r) = bEqA v r :=
  hasFreeA_foIsBisimVA v r (r + 1) (r + 2) (r + 3) (r + 4)
    (ne_of_lt (lt_succ_self_pam r))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨1, by ring⟩))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨2, by ring⟩))
    (ne_of_lt (lt_of_lt_of_le (lt_succ_self_pam r) ⟨3, by ring⟩))

@[simp] theorem hasFreeA_foBisimA (v x y : PAM M) :
    hasFreeA v (foBisimA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foBisimA]
  set r := max x y + 1
  have hrx : r ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have hry : r ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foIsBisimA, hasFreeA_foPairInA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hr, h⟩; rcases h with h | (h | (h | h)) <;>
      first | exact absurd h hr | exact Or.inl h | exact Or.inr h
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hrx hv.symm; exact hry hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr
        (Or.inr (Or.inr rfl))]

@[simp] theorem hasFreeA_foMemQA (v x y : PAM M) :
    hasFreeA v (foMemQA x y) = bOrA (bEqA v x) (bEqA v y) := by
  dsimp only [foMemQA]
  set u := max x y + 1
  have hux : u ≠ x := ne_of_gt (lt_of_le_of_lt (le_max_left x y) (lt_succ_self_pam _))
  have huy : u ≠ y := ne_of_gt (lt_of_le_of_lt (le_max_right x y) (lt_succ_self_pam _))
  refine hasFreeA_eq_of_ne_zero_iff bOrA_bit_pam ?_
  simp only [hasFreeA_ex, hasFreeA_and, hasFreeA_foMemSA, hasFreeA_foBisimA,
    bAndA_ne_zero_iff_pam, bNotA_ne_zero_iff_pam, bOrA_ne_zero_iff_pam,
    bEqA_ne_zero_iff_pam, bEqA_zero_iff]
  constructor
  · rintro ⟨hu,
      h⟩; rcases h with (h | h) | (h | h) <;>
      [exact absurd h hu; exact Or.inr h; exact Or.inl h; exact absurd h hu]
  · intro h; refine ⟨?_, ?_⟩
    · intro hv; rcases h with rfl | rfl <;> [exact hux hv.symm; exact huy hv.symm]
    · rcases h with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inl (Or.inr rfl)]

end BisimFormulas

end OpenTuring.Theory.ZF.ORear.Internal
