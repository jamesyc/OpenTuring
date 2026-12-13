/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Numerals
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Deduction
public import OpenTuring.ClassicalProof.Arithmetic.Internal.EnumerationSoundness

/-! Internal derivability and Hilbert proof combinators. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model

section CProofCombinators

variable {M : Type*} [PAStructure M] [PAModel M]

/-! ### `PAFunN` and `PADefN` for `cIA`, `cQA`, `cMA`, `cEA`, `CProofA` -/

theorem paFun_pairC {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ pairC (PAM M) (fa xs) (fb xs)) :=
  paFunN_congr (fun xs ↦ (pairC_pam_eq (fa xs) (fb xs)).symm) (paFun_mPair hb ha)

theorem paFun_cIA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cIA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 4))
  simp [cIA, ofNatA_pam]

theorem paFun_cQA {k : ℕ} {fx fa : (Fin k → PAM M) → PAM M}
    (hx : PAFunN k fx) (ha : PAFunN k fa) :
    PAFunN k (fun xs ↦ cQA (PAM M) (fx xs) (fa xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hx)) (paFun_const 5))
  simp [cQA, ofNatA_pam]

theorem paFun_cMA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cMA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 6))
  simp [cMA, ofNatA_pam]

theorem paFun_cEA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cEA (PAM M) (fa xs) (fb xs)) := by
  refine paFunN_congr (fun xs ↦ ?_)
    (paFun_add (paFun_mul (paFun_const 4) (paFun_pairC ha hb)) (paFun_const 7))
  simp [cEA, ofNatA_pam]

theorem paFun_cFA (k : ℕ) : PAFunN k (fun _ : Fin k → PAM M ↦ cFA (PAM M)) := by
  simpa [cFA, ofNatA_pam] using paFun_const (M := M) 2

theorem paFun_cAxA16A {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA16A (PAM M) (fa xs) (fd xs) (fh xs)) := by
  have hcF := paFun_cFA (M := M) k
  exact paFun_cIA (paFun_cQA hh (paFun_cIA (paFun_cIA (paFun_cQA hh ha) hcF) hd))
    (paFun_cIA (paFun_cIA (paFun_cQA hh hd) hcF) ha)

theorem paFun_cAxA2A {k : ℕ} {fd fh : (Fin k → PAM M) → PAM M}
    (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA2A (PAM M) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cQA hh (paFun_cEA hd hh)) (paFun_cFA k)

theorem paFun_cAxA5'A {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxA5'A (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cQA hd (paFun_cQA ha hh)) (paFun_cQA ha (paFun_cQA hd hh))

theorem paFun_cAxA7A {k : ℕ} {fa fd fh fu : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) (hu : PAFunN k fu) :
    PAFunN k (fun xs ↦ cAxA7A (PAM M) (fa xs) (fd xs) (fh xs) (fu xs)) :=
  paFun_cIA (paFun_cIA (paFun_cIA ha hu) hd) (paFun_cIA (paFun_cIA hd ha) (paFun_cIA hh ha))

theorem paFun_cVMQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cVMQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cMA hd hh) (paFun_cQA ha (paFun_cMA hd hh))

theorem paFun_cA34QA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cA34QA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cIA (paFun_cQA ha (paFun_cIA (paFun_cMA ha hh) (paFun_cMA ha hd)))
    (paFun_cIA (paFun_cQA ha (paFun_cIA (paFun_cMA hh ha) (paFun_cMA hd ha))) (paFun_cFA k)))
    (paFun_cEA hd hh)

theorem paFun_cHBA {k : ℕ} {fa fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHBA (PAM M) (fa xs) (fh xs)) :=
  paFun_cQA hh (paFun_cIA ha (paFun_cIA (paFun_cQA hh (paFun_cIA ha (paFun_cMA ha hh)))
    (paFun_cFA k)))

theorem paFun_cSubQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cSubQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA ha (paFun_cIA (paFun_cMA hh ha) (paFun_cMA hd ha))

theorem paFun_cHSA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHSA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA hd (paFun_cIA ha (paFun_cIA (paFun_cQA hd (paFun_cIA (paFun_cSubQA ha hd hh)
    (paFun_cHBA ha hh))) (paFun_cFA k)))

theorem paFun_cHPA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cHPA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA hh (paFun_cIA (paFun_cHSA ha hd hh) (paFun_cMA ha hh))

theorem paFun_cCoreQA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cCoreQA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cQA ha (paFun_cIA (paFun_cHBA ha hh) (paFun_cIA (paFun_cHPA ha hd hh) (paFun_cFA k)))

theorem paFun_cAxGA {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ cAxGA (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cIA (paFun_cVMQA ha hd hh) (paFun_cIA (paFun_cA34QA ha hd hh)
    (paFun_cCoreQA ha hd hh))) (paFun_cFA k)

theorem paDef_isCProofStepA {k : ℕ} {fa fb fi : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) (hi : PAFunN k fi) :
    PADefN k (fun xs ↦ IsCProofStepA (PAM M) (fa xs) (fb xs) (fi xs)) := by
  have hfs := paFun_mBeta ha hb hi
  have h0 : PADefN k (fun xs ↦ mBeta (fa xs) (fb xs) (fi xs) = 0) :=
    paDef_eq hfs (paFun_const 0)
  have htri : ∀ {g : PAM M → PAM M → PAM M → PAM M},
      (∀ {m : ℕ} {fa' fd' fh' : (Fin m → PAM M) → PAM M},
        PAFunN m fa' → PAFunN m fd' → PAFunN m fh' → PAFunN m (fun xs ↦
          g (fa' xs) (fd' xs) (fh' xs))) →
      PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
        ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ s = g a₀ d₀ h₀) := by
    intro g hg
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        zs (Fin.last k).castSucc.castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 1)).castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 2)) ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) =
          g (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k +
            2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw) (paDef_and (paDef_le p2 hsw)
        (paDef_eq hsw (hg p0 p1 p2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have h16 := htri (g := cAxA16A (PAM M)) (fun h1 h2 h3 ↦ paFun_cAxA16A h1 h2 h3)
  have h2 : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ d₀ h₀ : PAM M, d₀ ≤ s ∧ h₀ ≤ s ∧ s = cAxA2A (PAM M) d₀ h₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1))
    have hsw := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
          (fi (Fin.init (Fin.init zs)))
        zs (Fin.last k).castSucc ≤ s ∧ zs (Fin.last (k + 1)) ≤ s ∧
        s = cAxA2A (PAM M) (zs (Fin.last k).castSucc) (zs (Fin.last (k + 1)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw) (paDef_eq hsw (paFun_cAxA2A p0 p1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have h5 := htri (g := cAxA5'A (PAM M)) (fun h1 h2 h3 ↦ paFun_cAxA5'A h1 h2 h3)
  have h7 : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ u₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ u₀ ≤ d₀ ∧
        s = cAxA7A (PAM M) a₀ d₀ h₀ u₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc.castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2)).castSucc
    have p3 := paFun_proj (M := M) (Fin.last (k + 3))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken hfs)))
    have hbdy : PADefN (k + 4) (fun zs : Fin (k + 4) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fb (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fi (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
        zs (Fin.last k).castSucc.castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 2)).castSucc ≤ s ∧
        zs (Fin.last (k + 3)) ≤ zs (Fin.last (k + 1)).castSucc.castSucc ∧
        s = cAxA7A (PAM M) (zs (Fin.last k).castSucc.castSucc.castSucc)
          (zs (Fin.last (k + 1)).castSucc.castSucc) (zs (Fin.last (k + 2)).castSucc)
          (zs (Fin.last (k + 3)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_le p3 p1)
          (paDef_eq hsw (paFun_cAxA7A p0 p1 p2 p3)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex (paDef_ex hbdy))))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hG : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
        s = cAxGA (PAM M) a₀ d₀ h₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
          (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs))))
        zs (Fin.last k).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc ≤ s ∧
        zs (Fin.last (k + 2)) ≤ s ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 1)).castSucc ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 2)) ∧
        s = cAxGA (PAM M) (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc)
          (zs (Fin.last (k + 2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_not (paDef_eq p0 p1))
          (paDef_and (paDef_not (paDef_eq p0 p2))
            (paDef_eq hsw (paFun_cAxGA p0 p1 p2))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hmp : PADefN k (fun xs ↦ ∃ j₁ j₂ : PAM M, j₁ < fi xs ∧ j₂ < fi xs ∧
      mBeta (fa xs) (fb xs) j₁ =
        cIA (PAM M) (mBeta (fa xs) (fb xs) j₂) (mBeta (fa xs) (fb xs) (fi xs))) := by
    have pj1 := paFun_proj (M := M) (Fin.last k).castSucc
    have pj2 := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) < fi (Fin.init (Fin.init zs)) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs))) (zs (Fin.last k).castSucc)
          =
          cIA (PAM M) (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (zs (Fin.last (k + 1))))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (fi (Fin.init (Fin.init zs))))) :=
      paDef_and (paDef_lt pj1 hfi2) (paDef_and (paDef_lt pj2 hfi2)
        (paDef_eq (paFun_mBeta hfa2 hfb2 pj1) (paFun_cIA (paFun_mBeta hfa2 hfb2 pj2) hfs2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hgen : PADefN k (fun xs ↦ ∃ j d₀ : PAM M, j < fi xs ∧
      d₀ ≤ mBeta (fa xs) (fb xs) (fi xs) ∧
      mBeta (fa xs) (fb xs) (fi xs) = cQA (PAM M) d₀ (mBeta (fa xs) (fb xs) j)) := by
    have pj := paFun_proj (M := M) (Fin.last k).castSucc
    have pd := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) ≤
          mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (fi (Fin.init (Fin.init zs))) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
          (fi (Fin.init (Fin.init zs))) =
          cQA (PAM M) (zs (Fin.last (k + 1)))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (zs (Fin.last k).castSucc))) :=
      paDef_and (paDef_lt pj hfi2) (paDef_and (paDef_le pd hfs2)
        (paDef_eq hfs2 (paFun_cQA pd (paFun_mBeta hfa2 hfb2 pj))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  refine paDefN_congr (fun xs ↦ ?_)
    (paDef_or h0 (paDef_or h16 (paDef_or h2 (paDef_or h5 (paDef_or h7 (paDef_or hG
      (paDef_or hmp hgen)))))))
  simp only [IsCProofStepA, betaA_pam_eq, zeroA_pam, leA_pam_iff, ltA_pam_iff]

theorem paDef_cProofA {k : ℕ} {fw : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw) :
    PADefN k (fun xs ↦ CProofA (PAM M) (fw xs)) := by
  have pLen := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
  have pa := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
  have pb := paFun_proj (M := M) (Fin.last (k + 2))
  have pi := paFun_proj (M := M) (Fin.last (k + 3))
  have hsteps : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      ∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) := by
    refine paDefN_congr (fun zs ↦ ?_)
      (paDef_all (paDef_imp (paDef_le pi (paFun_weaken pLen))
        (paDef_isCProofStepA (paFun_weaken pa) (paFun_weaken pb) pi)))
    simp only [Fin.snoc_last, Fin.init_snoc]
  have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      (∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
          (zs (Fin.last k).castSucc.castSucc) = fw (Fin.init (Fin.init (Fin.init zs)))) :=
    paDef_and hsteps (paDef_eq (paFun_mBeta pa pb pLen) (paFun_weaken (paFun_weaken
      (paFun_weaken hw))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  constructor
  · rintro ⟨len, a, b, hs, he⟩
    refine ⟨cPairA (PAM M) len (cPairA (PAM M) a b), ?_, ?_⟩
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, leA_pam_iff] at hs ⊢
      exact hs
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, betaA_pam_eq] at he ⊢
      exact he
  · rintro ⟨n, hs, he⟩
    refine ⟨cFstA (PAM M) n, cFstA (PAM M) (cSndA (PAM M) n), cSndA (PAM M) (cSndA (PAM M) n), ?_,
      ?_⟩
    · simpa [leA_pam_iff] using hs
    · simpa [betaA_pam_eq] using he

/-! ### Base Rules & Łukasiewicz Propositional Combinators in `CProofA (PAM M)` -/

/-- The witness remains quantified inside the quantifier over the hull. -/
noncomputable def shiftedCore (a d h : PAM M) : PAM M :=
  cQA _ a (cQA _ h (cIA _ (cHBA _ a h) (cIA _ (cHPA _ a d h) (cFA _))))

/-- Two sufficient presentations. Only the bundled gate requires
unrestricted exchange to move the extra witness binder. -/
inductive BindingRules (P : PAM M → Prop) : Prop
  | bundled
      (exchange : ∀ a d h, P (cAxA5'A _ a d h))
      (gate : ∀ a d h : PAM M, a ≠ d → a ≠ h → P (cAxGA _ a d h))
  | shifted
      (uniform : ∀ x y p, P (cIA _ p (cQA _ x p)) →
        P (cIA _ (cQA _ y p) (cQA _ x (cQA _ y p))))
      (gate : ∀ a d h : PAM M, a ≠ d → a ≠ h →
        P (cVMQA _ a d h) ∧ P (cA34QA _ a d h) ∧ P (cIA _ (shiftedCore a d h) (cFA _)))

/-- A definable proof predicate for the internal natural-deduction compiler.
A target may provide the original bundle or the three rules separately,
with a second binder on the hull. The default is the certificate checker. -/
class HilbertTarget (M : Type*) [PAStructure M] [PAModel M] where
  proves : PAM M → Prop
  defined {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PADefN k (fun xs ↦ proves (f xs))
  zero : proves (0 : PAM M)
  axA16 (a d h : PAM M) : proves (cAxA16A (PAM M) a d h)
  axA2 (d h : PAM M) : proves (cAxA2A (PAM M) d h)
  axA7 (a d h u : PAM M) (hu : u ≤ d) : proves (cAxA7A (PAM M) a d h u)
  mp {a b : PAM M} (hab : proves (cIA (PAM M) a b)) (ha : proves a) :
    proves b
  gen (d : PAM M) {a : PAM M} (ha : proves a) :
    proves (cQA (PAM M) d a)
  binding : BindingRules proves

noncomputable instance (priority := low) certificateTarget : HilbertTarget M where
  proves := CProofA (PAM M)
  defined := paDef_cProofA
  zero := by
    simpa [zeroA_pam] using cProofA_zero (pam_models_PA (M := M))
  axA16 a d h := cProofA_axA16 pam_models_PA a d h
  axA2 d h := cProofA_axA2 pam_models_PA d h
  axA7 a d h u hu := cProofA_axA7 pam_models_PA ((leA_pam_iff u d).mpr hu)
  mp hab ha := cProofA_mp pam_models_PA hab ha
  gen d {_} ha := cProofA_gen pam_models_PA d ha
  binding := .bundled (fun a d h => cProofA_axA5' pam_models_PA a d h)
    (fun _ _ _ ad ah => cProofA_axG pam_models_PA ad ah)

theorem left_le_cIP (a b : PAM M) : a ≤ cIA (PAM M) a b :=
  (leA_pam_iff a _).mp (pa_left_le_cI pam_models_PA a b)

theorem right_le_cIP (a b : PAM M) : b ≤ cIA (PAM M) a b :=
  (leA_pam_iff b _).mp (pa_right_le_cI pam_models_PA a b)

theorem left_le_cQP (x a : PAM M) : x ≤ cQA (PAM M) x a :=
  (leA_pam_iff x _).mp (pa_left_le_cQ pam_models_PA x a)

theorem right_le_cQP (x a : PAM M) : a ≤ cQA (PAM M) x a :=
  (leA_pam_iff a _).mp (pa_right_le_cQ pam_models_PA x a)

theorem left_lt_cMP (a b : PAM M) : a < cMA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h5 : (0 : PAM M) < ofNatA (PAM M) 6 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cMA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h5 with ⟨w, hw⟩
    exact ⟨w, by unfold cMA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cMP (a b : PAM M) : b < cMA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : b ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h5 : (0 : PAM M) < ofNatA (PAM M) 6 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cMA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h5 with ⟨w, hw⟩
    exact ⟨w, by unfold cMA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem left_lt_cEP (a b : PAM M) : a < cEA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h3 : (0 : PAM M) < ofNatA (PAM M) 7 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cEA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h3 with ⟨w, hw⟩
    exact ⟨w, by unfold cEA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cEP (a b : PAM M) : b < cEA (PAM M) a b := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : b ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a b)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h3 : (0 : PAM M) < ofNatA (PAM M) 7 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a b)) (cEA (PAM M) a b) :=
    by
    rcases (ltA_pam_iff _ _).mpr h3 with ⟨w, hw⟩
    exact ⟨w, by unfold cEA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem right_lt_cQP (x a : PAM M) : x < cQA (PAM M) x a := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : x ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_right_le_pairC pam_models_PA a x)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h2 : (0 : PAM M) < ofNatA (PAM M) 5 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x)) (cQA (PAM M) x a) :=
    by
    rcases (ltA_pam_iff _ _).mpr h2 with ⟨w, hw⟩
    exact ⟨w, by unfold cQA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

theorem body_lt_cQP (x a : PAM M) : a < cQA (PAM M) x a := by
  have h4 : ltA (PAM M) (zeroA (PAM M)) (ofNatA (PAM M) 4) :=
    (pa_ofNat_lt_iff pam_models_PA).mpr (by decide : 0 < 4)
  have hle : a ≤ mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x) :=
    (leA_pam_iff _ _).mp (pa_le_trans pam_models_PA (pa_left_le_pairC pam_models_PA a x)
      (pa_le_mul_self_left pam_models_PA (ofNatA (PAM M) 4) _ h4))
  have h2 : (0 : PAM M) < ofNatA (PAM M) 5 := by
    rw [ofNatA_pam, pam_cast_0, natCast_lt_iff]; decide
  have hlt : ltA (PAM M) (mulA (PAM M) (ofNatA (PAM M) 4) (pairC (PAM M) a x)) (cQA (PAM M) x a) :=
    by
    rcases (ltA_pam_iff _ _).mpr h2 with ⟨w, hw⟩
    exact ⟨w, by unfold cQA; simp only [addA_pam, ← hw, zero_add]⟩
  exact lt_of_le_of_lt hle ((ltA_pam_iff _ _).mp hlt)

section Target
variable [J : HilbertTarget M]

theorem cProof_zero : J.proves (0 : PAM M) :=
  J.zero

theorem cProof_axA16 (a d h : PAM M) : J.proves (cAxA16A (PAM M) a d h) :=
  J.axA16 a d h

theorem cProof_axA2 (d h : PAM M) : J.proves (cAxA2A (PAM M) d h) :=
  J.axA2 d h

omit J in
theorem cProof_axA5' (a d h : PAM M) : CProofA (PAM M) (cAxA5'A _ a d h) :=
  cProofA_axA5' pam_models_PA a d h

theorem cProof_axA7 (a d h u : PAM M) (hu : u ≤ d) : J.proves (cAxA7A (PAM M) a d h u) :=
  J.axA7 a d h u hu

theorem cProof_mp {a b : PAM M} (hab : J.proves (cIA (PAM M) a b)) (ha : J.proves a) :
    J.proves b :=
  J.mp hab ha

theorem cProof_gen (d : PAM M) {a : PAM M} (ha : J.proves a) :
    J.proves (cQA (PAM M) d a) :=
  J.gen d ha

/-! ### Łukasiewicz Propositional Combinators -/

-- The 35-step condensed detachment derivation (`cluk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem cluk1 (v0 v1 v2 v3 : PAM M) (h0 : v1 ≤ v2) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) v2 v0) (cIA (PAM M) v3 v0))) :=
  cProof_axA7 v0 v2 v3 v1 h0

private theorem cluk2 (v0 v1 v2 v3 v4 : PAM M) (h0 : v3 ≤ v0) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))
      (cIA (PAM M) v1 v3)) (cIA (PAM M) v4 (cIA (PAM M) v1 v3))) :=
  cProof_mp (cluk1 (cIA (PAM M) v1 v3) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)) v4
    (le_trans (left_le_cIP v0 v1) (left_le_cIP _ _))) (cluk1 v1 v3 v0 v2 h0)

private theorem cluk3 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v2 ≤ v3) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M)
      (cIA (PAM M) v3 v1) (cIA (PAM M) v4 v1))) (cIA (PAM M) v5 (cIA (PAM M) (cIA (PAM M) v3 v1)
      (cIA (PAM M) v4 v1)))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) v3 v1) (cIA (PAM M) v4 v1)) (cIA (PAM M) v1 v2)
    (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v5
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk2 v3 v1 v4 v2 v0 h0)

private theorem cluk4 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v1)
      (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk3 (cIA (PAM M) v1 0) v1 v2 (cIA (PAM M) v1 v2) v3 v0 (right_le_cIP v1 v2))
    (cluk1 v1 0 (cIA (PAM M) v1 v2) v3 (zero_le_pam _))

private theorem cluk5 (v0 v1 v2 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v0) (cIA (PAM M) v2 v0)) :=
  cProof_mp (cluk4 0 v0 v1 v2) cProof_zero

private theorem cluk6 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v1 v2))
      (cIA (PAM M) v3 (cIA (PAM M) v1 v2))) :=
  cProof_mp (cluk1 (cIA (PAM M) v1 v2) v1 (cIA (PAM M) v0 v1) v3 (right_le_cIP v0 v1))
    (cluk5 v1 v2 v0)

private theorem cluk7 (v0 v1 v2 v3 v4 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2))
      (cIA (PAM M) v3 v1)) (cIA (PAM M) v4 (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 v1) (cIA (PAM M) v1 v2) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v4
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk6 v3 v1 v2 v0)

private theorem cluk8 (v0 v1 v2 v3 v4 v5 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) v3
      (cIA (PAM M) v2 v4))) (cIA (PAM M) v5 (cIA (PAM M) v3 (cIA (PAM M) v2 v4)))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 (cIA (PAM M) v2 v4)) (cIA (PAM M) v1 v2) (cIA (PAM M) v0
    (cIA (PAM M) v1 v2)) v5
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk7 v3 v2 v4 v1 v0)

private theorem cluk9 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk8 (cIA (PAM M) v3 0) v1 v2 (cIA (PAM M) (cIA (PAM M) v1 v2) v3) v3 v0)
    (cluk1 v3 0 (cIA (PAM M) v1 v2) v2 (zero_le_pam _))

private theorem cluk10 (v0 v1 v2 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v1 v2)) :=
  cProof_mp (cluk9 0 v0 v1 v2) cProof_zero

private theorem cluk11 (v0 v1 v2 : PAM M) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))) :=
  cProof_mp (cluk10 (cIA (PAM M) v1 0) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)))
    (cluk1 v1 0 v0 v2 (zero_le_pam _))

private theorem cluk12 (v0 v1 v2 v3 v4 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v2)) v0) (cIA (PAM M) v4 v0)) :=
  cProof_mp (cluk1 v0 v1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v3 v2)) v4
    (le_trans (le_trans (right_le_cIP v0 v1) (left_le_cIP _ _)) (left_le_cIP _ _)))
    (cluk11 (cIA (PAM M) v0 v1) v2 v3)

private theorem cluk13 (v0 v1 v2 v3 v4 v5 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M)
      (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) (cIA (PAM M) v5 (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3)))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3)) v1
    (cIA (PAM M) v0 v1) v5
    (right_le_cIP v0 v1)) (cluk12 v1 v2 v3 v4 v0)

private theorem cluk14 (v0 v1 v2 v3 v4 v5 v6 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA
      (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) (cIA (PAM M) v5 v1)) (cIA (PAM M) v6
      (cIA (PAM M) v5 v1))) :=
  cProof_mp (cluk1 (cIA (PAM M) v5 v1) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
    (cIA (PAM M) v4 v3))
    (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))) v6
    (right_le_cIP v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3) (cIA (PAM M) v4 v3))))
      (cluk13 v5 v1 v2 v3 v4 v0)

private theorem cluk15 (v0 v1 v2 v3 v4 v5 v6 v7 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) v3
      (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5) (cIA (PAM M) v6 v5))))
      (cIA (PAM M) v7 (cIA (PAM M) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5)
        (cIA (PAM M) v6 v5))))) :=
  cProof_mp (cluk1 (cIA (PAM M) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v4) v5)
    (cIA (PAM M) v6 v5))) (cIA (PAM M) v1 v2) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) v7
    (right_le_cIP v0 (cIA (PAM M) v1 v2))) (cluk14 v3 v2 v4 v5 v6 v1 v0)

private theorem cluk16 (v0 v1 v2 v3 v4 v5 : PAM M) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2)
      (cIA (PAM M) v3 v4)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (cIA (PAM M) v3 v4)))) :=
  cProof_mp (cluk15 (cIA (PAM M) (cIA (PAM M) v3 v4) 0) v1 v2 (cIA (PAM M) (cIA (PAM M) v1 v2)
    (cIA (PAM M) v3 v4)) v5 v4 v3 v0)
    (cluk1 (cIA (PAM M) v3 v4) 0 (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (zero_le_pam _))

private theorem cluk17 (v0 v1 v2 v3 v4 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v3)) (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v1 v4) v3) (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk16 0 v0 v1 v2 v3 v4) cProof_zero

private theorem cluk18 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v3)) (cIA (PAM M)
      (cIA (PAM M) v0 v3) (cIA (PAM M) v2 v3))) :=
  cProof_mp (cluk17 (cIA (PAM M) v3 0) v0 (cIA (PAM M) v0 v3) (cIA (PAM M) v2 v3) v1)
    (cluk1 v3 0 v0 v2 (zero_le_pam _))

private theorem cluk19 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) v0 (cIA (PAM M) v1 v2)) (cIA (PAM M) (cIA (PAM M)
      (cIA (PAM M) v0 v3) v2) (cIA (PAM M) v1 v2))) :=
  cProof_mp (cluk18 v0 v3 (cIA (PAM M) (cIA (PAM M) v0 v3) v2) (cIA (PAM M) v1 v2))
    (cluk11 (cIA (PAM M) v0 v3) v2 v1)

private theorem cluk20 (v0 v1 v2 v3 v4 : PAM M) (h0 : v1 ≤ v2) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v3)
      (cIA (PAM M) v4 v0)) (cIA (PAM M) (cIA (PAM M) v2 v0) (cIA (PAM M) v4 v0))) :=
  cProof_mp (cluk19 (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M) v2 v0) (cIA (PAM M) v4 v0) v3)
    (cluk1 v0 v1 v2 v4 h0)

private theorem cluk21 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ v0) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))
      (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4))
      (cIA (PAM M) v5 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4))) :=
  cProof_mp (cluk1 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v3) v0) v4) (cIA (PAM M) v2 v1)
    (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1)) v5
    (right_le_cIP (cIA (PAM M) v0 v1) (cIA (PAM M) v2 v1))) (cluk20 v1 v3 v0 v4 v2 h0)

private theorem cluk22 (v0 v1 v2 v3 v4 v5 : PAM M) (h0 : v3 ≤ cIA (PAM M) v4 v2) (h1 : v5 ≤ v4) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v4 v2)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4)
      (cIA (PAM M) v1 v2)))) :=
  cProof_mp (cluk21 (cIA (PAM M) v4 v2) (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) v2 v5) v4) v3
    (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v2 v5) v4) (cIA (PAM M) v1 v2)) v0 h0)
    (cluk21 v4 v2 v1 v5 (cIA (PAM M) v1 v2) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v2) v3)
      (cIA (PAM M) v4 v2)) h1)

private theorem cluk23 (v0 v1 v2 v3 v4 : PAM M) (h0 : v2 ≤ cIA (PAM M) v3 v1) (h1 : v4 ≤ v3) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v4) v3)
      (cIA (PAM M) v0 v1))) :=
  cProof_mp (cluk22 0 v0 v1 v2 v3 v4 h0 h1) cProof_zero

private theorem cluk24 (v0 v1 v2 v3 v4 : PAM M) (h0 : v4 ≤ v0) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2)
      (cIA (PAM M) v3 v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v1 v4) v0)
      (cIA (PAM M) v3 v1))) :=
  cProof_mp (cluk17 (cIA (PAM M) (cIA (PAM M) v3 v1) 0) (cIA (PAM M) v0 v1) (cIA (PAM M)
    (cIA (PAM M) v1 v4) v0) (cIA (PAM M) v3 v1) v2)
    (cluk23 v3 v1 0 v0 v4 (zero_le_pam _) h0)

private theorem cluk25 (v0 v1 v2 v3 : PAM M) (h0 : v2 ≤ v3) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v3) (cIA (PAM M)
      (cIA (PAM M) v3 v1) (cIA (PAM M) v0 v1))) :=
  cProof_mp (cluk24 v3 (cIA (PAM M) v0 v1) (cIA (PAM M) v0 v1) (cIA (PAM M) v3 v1) v2 h0) (cluk18 v3
    (cIA (PAM M) v0 v1) v0 v1)

private theorem cluk26 (v0 v1 : PAM M) : J.proves (cIA (PAM M) v0 (cIA (PAM M) v1 v1)) :=
  cProof_mp (cluk6 (cIA (PAM M) v1 0) v1 v1 v0) (cluk5 v1 0 v1)

theorem cProof_cId (a : PAM M) : J.proves (cIA (PAM M) a a) :=
  cProof_mp (cluk26 0 a) cProof_zero

private theorem cluk28 (v0 v1 v2 : PAM M) (h0 : v1 ≤ v2) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) v2 v0) v0)) :=
  cProof_mp (cluk24 v2 v0 v0 (cIA (PAM M) v2 v0) v1 h0) (cProof_cId (cIA (PAM M)
    (cIA (PAM M) v2 v0) v0))

private theorem cluk29 (v0 v1 : PAM M) :
    J.proves (cIA (PAM M) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) v1)) :=
  cProof_mp (cluk10 (cIA (PAM M) v1 0) v0 (cIA (PAM M) (cIA (PAM M) v0 v1) v1)) (cluk28 v1 0 v0
    (zero_le_pam _))

private theorem cluk30 (v0 v1 v2 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M)
    (cIA (PAM M) v0 v2) v1) v1)) :=
  cProof_mp (cluk18 v0 v2 (cIA (PAM M) (cIA (PAM M) v0 v2) v1) v1) (cluk29 (cIA (PAM M) v0 v2) v1)

private theorem cluk31 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) (cIA (PAM M)
      (cIA (PAM M) (cIA (PAM M) v0 v3) v1) v1)) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v3) v1)
      v1)) :=
  cProof_mp (cluk30 (cIA (PAM M) v0 v1) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v3) v1) v1) v2)
    (cluk30 v0 v1 v3)

private theorem cluk32 (v0 v1 v2 v3 : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2)
      v3) (cIA (PAM M) (cIA (PAM M) v0 v2) v3)) :=
  cProof_mp (cluk25 (cIA (PAM M) v0 v2) v3 (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2)
    (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) v0 v1) v2) v2) le_rfl) (cluk31 v0 v2 v3 v1)

theorem cProof_cB (a b c : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) (cIA (PAM M) b c)
      (cIA (PAM M) a c))) :=
  cProof_mp (cluk32 a c b (cIA (PAM M) (cIA (PAM M) b c) (cIA (PAM M) a c))) (cluk25 a c b b le_rfl)

theorem cProof_cPeirce (a b : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) a b) a) a) :=
  cProof_mp (cluk30 a a b) (cProof_cId a)

theorem cProof_cK (a b : PAM M) : J.proves (cIA (PAM M) a (cIA (PAM M) b a)) :=
  cProof_mp (cluk10 (cIA (PAM M) 0 b) a (cIA (PAM M) b a)) (cluk10 0 b a)

theorem cProof_cComp {a b c : PAM M} (hab : J.proves (cIA (PAM M) a b))
    (hbc : J.proves (cIA (PAM M) b c)) : J.proves (cIA (PAM M) a c) :=
  cProof_mp (cProof_mp (cProof_cB a b c) hab) hbc

theorem cProof_cSwap (a b c : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b c)) (cIA (PAM M) b
      (cIA (PAM M) a c))) :=
  cProof_cComp (cProof_cB a (cIA (PAM M) b c) c)
    (cProof_mp (cProof_cB b (cIA (PAM M) (cIA (PAM M) b c) c) (cIA (PAM M) a c)) (cluk29 b c))

theorem cProof_cB' (a b c : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) b c) (cIA (PAM M) (cIA (PAM M) a b)
      (cIA (PAM M) a c))) :=
  cProof_mp (cProof_cSwap (cIA (PAM M) a b) (cIA (PAM M) b c) (cIA (PAM M) a c)) (cProof_cB a b c)

theorem cProof_cContr (a b : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) a b)) (cIA (PAM M) a b)) :=
  cProof_cComp (cProof_mp (cProof_cB (cIA (PAM M) (cIA (PAM M) a b) a) a (cIA (PAM M) a b))
    (cProof_cPeirce a b)) (cProof_cPeirce (cIA (PAM M) a b) a)

theorem cProof_cS (a b c : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b c)) (cIA (PAM M) (cIA (PAM M) a b)
      (cIA (PAM M) a c))) :=
  cProof_cComp
    (cProof_mp (cProof_cB' a (cIA (PAM M) b c) (cIA (PAM M) (cIA (PAM M) a b) (cIA (PAM M) a c)))
      (cProof_cB' a b c))
    (cProof_cComp (cProof_cSwap a (cIA (PAM M) a b) (cIA (PAM M) a c))
      (cProof_mp (cProof_cB' (cIA (PAM M) a b) (cIA (PAM M) a (cIA (PAM M) a c)) (cIA (PAM M) a c))
        (cProof_cContr a c)))

theorem cProof_cExFalso (x : PAM M) : J.proves (cIA (PAM M) (cFA (PAM M)) x) := by
  let T := cIA (PAM M) (cFA (PAM M)) (cFA (PAM M))
  have h1 : J.proves (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) 0 x) (cFA (PAM M))) T) :=
    cProof_mp (cProof_cK T _) (cProof_cId (cFA (PAM M)))
  have h2 : J.proves (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) 0 T) (cFA (PAM M))) x) :=
    cProof_mp (cProof_axA16 x T 0) (cProof_gen 0 h1)
  exact cProof_cComp (cProof_cK (cFA (PAM M)) (cQA (PAM M) 0 T)) h2


theorem cProof_cDne (x : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M))) x) :=
  cProof_cComp (cProof_mp (cProof_cB' (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M)) x)
    (cProof_cExFalso x)) (cProof_cPeirce x (cFA (PAM M)))

/-! ### Standard-List Context Helpers `CProofLP` (for Fixed Short Derivations) -/

noncomputable def cImpListP : List (PAM M) → PAM M → PAM M
  | [], φ => φ
  | a :: L, φ => cIA (PAM M) a (cImpListP L φ)

abbrev CProofLP (L : List (PAM M)) (φ : PAM M) : Prop :=
  J.proves (cImpListP L φ)

theorem cProofLP_of_proof {L : List (PAM M)} {φ : PAM M} (h : J.proves φ) :
    CProofLP L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact cProof_mp (cProof_cK _ a) ih

theorem cProofLP_head (a : PAM M) (L : List (PAM M)) : CProofLP (a :: L) a := by
  induction L with
  | nil => exact cProof_cId a
  | cons b L ih => exact cProof_mp (cProof_cSwap b a (cImpListP L a)) (cProof_mp (cProof_cK _ b) ih)

theorem cProofLP_tail {a : PAM M} {L : List (PAM M)} {φ : PAM M} (h : CProofLP L φ) :
    CProofLP (a :: L) φ :=
  cProof_mp (cProof_cK _ a) h

theorem cProofLP_mem {L : List (PAM M)} {φ : PAM M} (h : φ ∈ L) : CProofLP L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cProofLP_head φ L
    | tail _ hmem => exact cProofLP_tail (ih hmem)

private theorem cImpListP_mp (L : List (PAM M)) (a b : PAM M) :
    J.proves (cIA (PAM M) (cImpListP L (cIA (PAM M) a b)) (cIA (PAM M) (cImpListP L a)
      (cImpListP L b))) := by
  induction L with
  | nil => exact cProof_cId (cIA (PAM M) a b)
  | cons y L ih =>
    exact cProof_cComp (cProof_mp (cProof_cB' y _ _) ih) (cProof_cS y (cImpListP L a)
      (cImpListP L b))

theorem cProofLP_mp {L : List (PAM M)} {a b : PAM M}
    (h1 : CProofLP L (cIA (PAM M) a b)) (h2 : CProofLP L a) : CProofLP L b :=
  cProof_mp (cProof_mp (cImpListP_mp L a b) h1) h2

private theorem cImpListP_push_in (a : PAM M) (L : List (PAM M)) (b : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cImpListP L b)) (cImpListP L (cIA (PAM M) a b))) :=
      by
  induction L with
  | nil => exact cProof_cId (cIA (PAM M) a b)
  | cons x L ih =>
    exact cProof_cComp (cProof_cSwap a x (cImpListP L b)) (cProof_mp (cProof_cB' x _ _) ih)

theorem cProofLP_imp_intro {L : List (PAM M)} {a b : PAM M} (h : CProofLP (a :: L) b) :
    CProofLP L (cIA (PAM M) a b) :=
  cProof_mp (cImpListP_push_in a L b) h

theorem cProofLP_imp_elim {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cIA (PAM M) a b)) :
    CProofLP (a :: L) b :=
  cProofLP_mp (cProofLP_tail h) (cProofLP_head a L)

/-! ### Quantifier basics from `A16`, `A5'`, `A2` -/

theorem cProof_cAxA16 (a d h : PAM M) :
    J.proves (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d a)
      (cFA (PAM M))) h))
      (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M))) a)) :=
  cProof_axA16 a h d

theorem cProof_cAxA6 (d h : PAM M) :
    J.proves (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d h)
      (cFA (PAM M)))) (cFA (PAM M))) h) :=
  cProof_mp (cProof_cAxA16 h d (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M))))
    (cProof_gen d (cProof_cId (cIA (PAM M) (cQA (PAM M) d h) (cFA (PAM M)))))

theorem cProof_cRM (d X Y : PAM M) (hXY : J.proves (cIA (PAM M) X Y)) :
    J.proves (cIA (PAM M) (cQA (PAM M) d X) (cQA (PAM M) d Y)) := by
  let arg := cIA (PAM M) (cQA (PAM M) d X) (cFA (PAM M))
  have hst1 := cProof_cComp (cProof_cAxA6 d X) hXY
  have hcontra := cProof_mp (cProof_cAxA16 arg d Y) (cProof_gen d hst1)
  refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne
    (cQA (PAM M) d Y)))
    (cProofLP_imp_intro ?_))
  exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hcontra) (cProofLP_head _ _))
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cProof_cAxA1 (a d h : PAM M) :
    J.proves (cIA (PAM M) (cQA (PAM M) d a) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h))
      (cQA (PAM M) d h))) := by
  let arg :=
    cIA (PAM M) (cQA (PAM M) d a) (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M)))
  have ht1 :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cFA (PAM M))) (cQA (PAM M) d (cIA (PAM M)
    (cQA (PAM M) d a) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 d a)) (cProofLP_head _ _))
  have hrm1 :
    J.proves (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d a) (cFA (PAM M))))
    (cQA (PAM M) d arg)) := by
    refine cProof_cRM d (cIA (PAM M) (cQA (PAM M) d a) (cFA (PAM M))) arg ?_
    refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_imp_intro (cProofLP_imp_intro ?_))
    exact cProofLP_mp (a := cQA (PAM M) d a)
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 := cProof_cComp ht1 hrm1
  have ht3 : J.proves (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) a h) (cFA (PAM M)))
      (cQA (PAM M) d (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))))) := by
    refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 d (cIA (PAM M) a h))) (cProofLP_head _ _))
  have hrm2 := cProof_cRM d (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))) arg
    (cProof_cK (cIA (PAM M) (cQA (PAM M) d (cIA (PAM M) a h)) (cFA (PAM M))) (cQA (PAM M) d a))
  have hbr2 := cProof_cComp ht3 hrm2
  have hant : J.proves (cIA (PAM M) (cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))) h) := by
    refine @cProofLP_imp_intro M _ _ J [] _ _ ?_
    have ha : CProofLP [cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))] a :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
        (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
          (cProofLP_mp (cProofLP_of_proof hbr1) (cProofLP_head _ _))))
    have hah : CProofLP [cIA (PAM M) (cQA (PAM M) d arg) (cFA (PAM M))] (cIA (PAM M) a h) :=
      cProofLP_mp (cProofLP_of_proof (cProof_cDne (cIA (PAM M) a h)))
        (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
          (cProofLP_mp (cProofLP_of_proof hbr2) (cProofLP_head _ _))))
    exact cProofLP_mp hah ha
  have hr0 := cProof_mp (cProof_cAxA16 arg d h) (cProof_gen d hant)
  refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_imp_intro
    (cProofLP_mp (cProofLP_of_proof (cProof_cDne (cQA (PAM M) d h))) (cProofLP_imp_intro ?_)))
  exact cProofLP_mp
    (cProofLP_mp (cProofLP_mp (cProofLP_of_proof hr0) (cProofLP_head _ _))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cProofLP_gen_list (d : PAM M) {L : List (PAM M)} {φ : PAM M} (h : CProofLP L φ) :
    CProofLP (L.map (cQA (PAM M) d)) (cQA (PAM M) d φ) := by
  induction L generalizing φ with
  | nil => exact cProof_gen d h
  | cons a _ ih =>
    have h1 := ih (cProofLP_imp_intro h)
    exact cProofLP_imp_elim
      (cProofLP_mp (cProofLP_of_proof (cProof_mp (cProof_cSwap (cQA (PAM M) d a)
        (cQA (PAM M) d (cIA (PAM M) a φ)) (cQA (PAM M) d φ)) (cProof_cAxA1 a d φ))) h1)

/-- Discharge a `cQA v`-mapped context whose members are all vacuous in `v`. -/
theorem cProofLP_discharge (v : PAM M) : ∀ (L : List (PAM M)) (ψ : PAM M),
    (∀ c ∈ L, J.proves (cIA (PAM M) c (cQA (PAM M) v c))) →
    CProofLP (L.map (cQA (PAM M) v)) ψ → CProofLP L ψ
  | [], _, _, h => h
  | a :: L, ψ, hL, h => by
    have h1 : CProofLP L (cIA (PAM M) (cQA (PAM M) v a) ψ) :=
      cProofLP_discharge v L _ (fun c hc ↦ hL c (List.Mem.tail _ hc)) (cProofLP_imp_intro h)
    exact cProofLP_mp (cProofLP_tail h1)
      (cProofLP_mp (cProofLP_of_proof (hL a (List.Mem.head _))) (cProofLP_head a L))

/-- Generalization over a context that is vacuous in the generalized variable. -/
theorem cProofLP_gen_vac (v : PAM M) {L : List (PAM M)} {φ : PAM M}
    (hL : ∀ c ∈ L, J.proves (cIA (PAM M) c (cQA (PAM M) v c))) (h : CProofLP L φ) :
    CProofLP L (cQA (PAM M) v φ) :=
  cProofLP_discharge v L _ hL (cProofLP_gen_list v h)

theorem cProof_cDomainD (x : PAM M) :
    J.proves (cIA (PAM M) (cQA (PAM M) x (cFA (PAM M))) (cFA (PAM M))) :=
  cProof_cComp (cProof_cRM x (cFA (PAM M)) (cEA (PAM M) 0 x) (cProof_cExFalso (cEA (PAM M) 0 x)))
    (cProof_axA2 0 x)

theorem cProofLP_mono {L₁ L₂ : List (PAM M)} {φ : PAM M} (hsub : ∀ x ∈ L₁, x ∈ L₂)
    (h : CProofLP L₁ φ) : CProofLP L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact cProofLP_of_proof h
  | cons a L₁ ih =>
    have h1 : CProofLP L₂ (cIA (PAM M) a φ) :=
      ih (fun x hx ↦ hsub x (List.Mem.tail a hx)) (cProofLP_imp_intro h)
    exact cProofLP_mp h1 (cProofLP_mem (hsub a (List.Mem.head _)))

/-- Double-negation introduction `x → ¬¬x`. -/
theorem cProof_cDni (x : PAM M) :
    J.proves (cIA (PAM M) x (cIA (PAM M) (cIA (PAM M) x (cFA (PAM M))) (cFA (PAM M)))) :=
  cluk29 x (cFA (PAM M))

/-! ### Conjunction combinators (`cAndA a b := ¬(a → ¬b)`) -/

/-- Coded conjunction `a ∧ b := ¬(a → ¬b)`. -/
noncomputable def cAndA (a b : PAM M) : PAM M :=
  cIA (PAM M) (cIA (PAM M) a (cIA (PAM M) b (cFA (PAM M)))) (cFA (PAM M))

/-- Coded biconditional `a ↔ b`. -/
noncomputable def cIffA (a b : PAM M) : PAM M :=
  cAndA (cIA (PAM M) a b) (cIA (PAM M) b a)

omit J in
theorem paFun_cAndA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cAndA (fa xs) (fb xs)) :=
  paFun_cIA (paFun_cIA ha (paFun_cIA hb (paFun_cFA k))) (paFun_cFA k)

omit J in
theorem paFun_cIffA {k : ℕ} {fa fb : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) :
    PAFunN k (fun xs ↦ cIffA (fa xs) (fb xs)) :=
  paFun_cAndA (paFun_cIA ha hb) (paFun_cIA hb ha)

theorem cProof_cAnd_intro {L : List (PAM M)} {a b : PAM M}
    (ha : CProofLP L a) (hb : CProofLP L b) : CProofLP L (cAndA a b) :=
  cProofLP_imp_intro (cProofLP_mp (cProofLP_mp (cProofLP_head _ _) (cProofLP_tail ha))
    (cProofLP_tail hb))

theorem cProof_cAnd_left {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cAndA a b)) :
    CProofLP L a :=
  cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
    (cProofLP_imp_intro (cProofLP_mp (cProofLP_tail h)
      (cProofLP_imp_intro (cProofLP_mp (cProofLP_of_proof (cProof_cExFalso (cIA (PAM M) b (cFA
        (PAM M)))))
        (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) (cProofLP_head _ _))))))

theorem cProof_cAnd_right {L : List (PAM M)} {a b : PAM M} (h : CProofLP L (cAndA a b)) :
    CProofLP L b :=
  cProofLP_mp (cProofLP_of_proof (cProof_cDne b))
    (cProofLP_imp_intro (cProofLP_mp (cProofLP_tail h)
      (cProofLP_imp_intro (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))))))

theorem cProof_cAnd_elimL (a b : PAM M) : J.proves (cIA (PAM M) (cAndA a b) a) :=
  @cProofLP_imp_intro M _ _ J [] (cAndA a b) a (cProof_cAnd_left (b := b) (cProofLP_head (cAndA a b)
    []))

theorem cProof_cAnd_elimR (a b : PAM M) : J.proves (cIA (PAM M) (cAndA a b) b) :=
  @cProofLP_imp_intro M _ _ J [] (cAndA a b) b (cProof_cAnd_right (a := a) (cProofLP_head (cAndA a b)
    []))

theorem cProof_cAnd_intro2 (a b : PAM M) :
    J.proves (cIA (PAM M) a (cIA (PAM M) b (cAndA a b))) :=
  @cProofLP_imp_intro M _ _ J [] a _ (cProofLP_imp_intro (cProof_cAnd_intro
    (cProofLP_mem (List.Mem.tail _ (List.Mem.head _))) (cProofLP_head b [a])))

theorem cProof_allVacuity (x y p : PAM M) (vac : J.proves (cIA _ p (cQA _ x p))) :
    J.proves (cIA _ (cQA _ y p) (cQA _ x (cQA _ y p))) := by
  cases J.binding with
  | bundled exchange _ => exact cProof_cComp (cProof_cRM y _ _ vac) (exchange x y p)
  | shifted uniform _ => exact uniform x y p vac

/-! ### Extraction of `VM`, `A34Q`, and `¬Core` from the gated `G` -/

theorem cProof_cVM (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    J.proves (cIA (PAM M) (cMA (PAM M) d h) (cQA (PAM M) a (cMA (PAM M) d h))) := by
  rcases J.binding with ⟨_, gate⟩ | ⟨_, parts⟩
  case shifted => exact (parts a d h had hah).1
  have hG := gate a d h had hah
  let VM := cVMQA (PAM M) a d h
  let R := cIA (PAM M) (cA34QA (PAM M) a d h) (cCoreQA (PAM M) a d h)
  have h1 := cProof_mp (cProof_cB' VM (cFA (PAM M)) R) (cProof_cExFalso R)
  exact cProof_mp (cProof_cDne VM) (cProof_cComp h1 hG)

theorem cProof_cA34Q (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    J.proves (cA34QA (PAM M) a d h) := by
  rcases J.binding with ⟨_, gate⟩ | ⟨_, parts⟩
  case shifted => exact (parts a d h had hah).2.1
  have hG := gate a d h had hah
  let VM := cVMQA (PAM M) a d h
  let A := cA34QA (PAM M) a d h
  let H := cCoreQA (PAM M) a d h
  have h1 := cProof_cComp (cProof_mp (cProof_cB' A (cFA (PAM M)) H) (cProof_cExFalso H))
    (cProof_cK (cIA (PAM M) A H) VM)
  exact cProof_mp (cProof_cDne A) (cProof_cComp h1 hG)

theorem cProof_shiftedHull (a d h : PAM M) (ad : a ≠ d) (ah : a ≠ h) :
    J.proves (cIA _ (shiftedCore a d h) (cFA _)) := by
  rcases J.binding with ⟨exchange, gate⟩ | ⟨_, parts⟩
  · have g := gate a d h ad ah
    let body := cIA (PAM M) (cHBA _ a h) (cIA _ (cHPA _ a d h) (cFA _))
    have no := cProof_cComp (cProof_cComp (cProof_cK (cCoreQA (PAM M) a d h) (cA34QA _ a d h))
      (cProof_cK (cIA _ (cA34QA _ a d h) (cCoreQA _ a d h)) (cVMQA _ a d h))) g
    exact cProof_cComp (exchange h a body)
      (cProof_cComp (cProof_cRM h _ _ no) (cProof_cDomainD h))
  · exact (parts a d h ad ah).2.2

end Target

theorem cProof_axG (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cAxGA (PAM M) a d h) := cProofA_axG pam_models_PA had hah

theorem cProof_cHull (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    CProofA (PAM M) (cIA (PAM M) (cCoreQA (PAM M) a d h) (cFA (PAM M))) := by
  let VM := cVMQA (PAM M) a d h
  let A := cA34QA (PAM M) a d h
  let H := cCoreQA (PAM M) a d h
  have hG : CProofA (PAM M) (cIA (PAM M) (cIA (PAM M) VM (cIA (PAM M) A H)) (cFA (PAM M))) :=
    cProof_axG a d h had hah
  have h1 := cProof_cComp (cProof_cK H A) (cProof_cK (cIA (PAM M) A H) VM)
  exact cProof_cComp h1 hG

end CProofCombinators

end OpenTuring.ClassicalProof.Arithmetic.Internal
