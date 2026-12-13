/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.CollectionSeparation

/-! Derive replacement in the predicate calculus. -/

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

section RepCoreP

private abbrev kB0 : BisimKit := bisimKit SOps.sOpsKit

/-- Bounded axiom predicate handling both `NDP.ax` and `NDP.ofPure` without requiring `noPure`. -/
def AxPRawBound (B : ℕ) (ψ : FOFormulaP) : Prop :=
  (∃ ψ₀ : FOFormula, ψ = toFormulaP ψ₀ ∧ AxPRaw (toFormulaP ψ₀)) ∨
  (AxPRaw ψ ∧ ψ.freshVar ≤ B)

def restrictBound_axPRaw :
    ∀ {Γ φ} (d : NDP AxPRaw Γ φ) (B : ℕ), d.varBound ≤ B →
      NDP (AxPRawBound B) Γ φ
  | _, _, .ax h, _, hB => .ax (Or.inr ⟨h, le_trans (le_max_left _ _) hB⟩)
  | _, _, .hyp h, _, _ => .hyp h
  | _, _, .weaken ψ d, B, hB =>
    .weaken ψ (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .impI d, B, hB => .impI (restrictBound_axPRaw d B hB)
  | _, _, .impE d1 d2, B, hB => by
    simp only [NDP.varBound, max_le_iff] at hB
    exact .impE (restrictBound_axPRaw d1 B hB.1) (restrictBound_axPRaw d2 B hB.2)
  | _, _, .efq φ d, B, hB =>
    .efq φ (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .dne d, B, hB => .dne (restrictBound_axPRaw d B hB)
  | _, _, .allI hfr d, B, hB =>
    .allI hfr (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .allE hbx hby d, B, hB =>
    .allE hbx hby (restrictBound_axPRaw d B (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) hB)))
  | _, _, .allDist d, B, hB =>
    .allDist (restrictBound_axPRaw d B (le_trans (le_max_right _ _) hB))
  | _, _, .eqRefl x, _, _ => .eqRefl x
  | _, _, .eqTrans x y z, _, _ => .eqTrans x y z
  | _, _, .eqMemL x y z, _, _ => .eqMemL x y z
  | _, _, .eqMemR x y z, _, _ => .eqMemR x y z
  | _, _, .eqPred xs idx y hidx hok, _, _ => .eqPred xs idx y hidx hok
  | _, _, .ofPure hpure d₀, _, _ => .ofPure (fun ψ₀ h₀ ↦ Or.inl ⟨ψ₀, rfl, hpure ψ₀ h₀⟩) d₀

theorem varBound_restrictBound_axPRaw :
    ∀ {Γ φ} (d : NDP AxPRaw Γ φ) (B : ℕ) (hB : d.varBound ≤ B),
      (restrictBound_axPRaw d B hB).varBound = d.varBound
  | _, _, .ax _, _, _ => rfl
  | _, _, .hyp _, _, _ => rfl
  | _, _, .weaken _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .impI d, B, hB => varBound_restrictBound_axPRaw d B hB
  | _, _, .impE d1 d2, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound,
      varBound_restrictBound_axPRaw d1 B _, varBound_restrictBound_axPRaw d2 B _]
  | _, _, .efq _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .dne d, B, hB => varBound_restrictBound_axPRaw d B hB
  | _, _, .allI _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .allE _ _ d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .allDist d, B, hB => by
    simp only [restrictBound_axPRaw, NDP.varBound, varBound_restrictBound_axPRaw d B _]
  | _, _, .eqRefl _, _, _ => rfl
  | _, _, .eqTrans _ _ _, _, _ => rfl
  | _, _, .eqMemL _ _ _, _, _ => rfl
  | _, _, .eqMemR _ _ _, _, _ => rfl
  | _, _, .eqPred _ _ _ _ _, _, _ => rfl
  | _, _, .ofPure _ _, _, _ => rfl

private theorem noPredA_of_foFormulaPToA_eq_toFormulaP {M : Type} [PAStructure M] [PAModel M]
    {φ : FOFormulaP} {ψ₀ : FOFormula} {c d h : ℕ}
    (heq : toFormulaP ψ₀ = .ex c (.and (foHullPP φ c d h) (foHullBP φ c d))) :
    noPredA (foFormulaPToA φ : PAM M) = 1 := by
  have h1 : noPredA (foFormulaPToA (toFormulaP ψ₀) : PAM M) = 1 := by
    rw [foFormulaPToA_toFormulaP]; exact noPredA_foFormulaToA ψ₀
  rw [heq] at h1
  rcases noPredA_bit (foFormulaPToA φ : PAM M) with h0 | h1'
  · exfalso
    simp only [foFormulaPToA_ex, foFormulaPToA_and, foFormulaPToA_foHullPP, foFormulaPToA_foHullBP,
      foHullPA, foHullBA, foHullSA, foSubA, fExA, fAndA, fNegA,
      noPredA_imp, noPredA_all, noPredA_mem, h0, bAndA,
      one_ne_zero_pam, ↓reduceIte] at h1
    exact zero_ne_one_pam h1
  · exact h1'

private theorem toFormulaP_inj : ∀ {φ₁ φ₂ : FOFormula}, toFormulaP φ₁ = toFormulaP φ₂ → φ₁ = φ₂
  | .bot, .bot, _ => rfl
  | .eq _ _, .eq _ _, h => by cases h; rfl
  | .mem _ _, .mem _ _, h => by cases h; rfl
  | .imp _ _, .imp _ _, h => by
    simp only [toFormulaP, FOFormulaP.imp.injEq] at h
    rw [toFormulaP_inj h.1, toFormulaP_inj h.2]
  | .all _ _, .all _ _, h => by
    simp only [toFormulaP, FOFormulaP.all.injEq] at h
    rw [h.1, toFormulaP_inj h.2]

private theorem fListHasA_listNatToA_eq_zero {M : Type} [PAStructure M] [PAModel M] :
    ∀ (xs : List ℕ) (v : ℕ), FOFormulaP.listUsesVar v xs = false →
      fListHasA (v : PAM M) (listNatToA xs : PAM M) = 0
  | [], _, _ => fListHasA_zero _
  | a :: xs, v, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff,
      FOFormulaP.natEq_eq_false_iff] at h
    rw [listNatToA_cons, fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' h.1, fListHasA_listNatToA_eq_zero xs v h.2⟩

private theorem usesVarA_foFormulaPToA_eq_zero {M : Type} [PAStructure M] [PAModel M] :
    ∀ (φ : FOFormulaP) (v : ℕ), φ.usesVar v = false →
      usesVarA (v : PAM M) (foFormulaPToA φ) = 0
  | .bot, _, _ => usesVarA_bot _
  | .eq a b, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    simp [foFormulaPToA, usesVarA_eq, bOrA, bEqA, natCast_ne_pam' h.1, natCast_ne_pam' h.2]
  | .mem a b, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    simp [foFormulaPToA, usesVarA_mem, bOrA, bEqA, natCast_ne_pam' h.1, natCast_ne_pam' h.2]
  | .pred p xs _, v, h => by
    simp only [FOFormulaP.usesVar] at h
    rw [foFormulaPToA, usesVarA_pred]
    exact fListHasA_listNatToA_eq_zero xs v h
  | .imp φ₁ φ₂, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at h
    rw [foFormulaPToA, usesVarA_imp, usesVarA_foFormulaPToA_eq_zero φ₁ v h.1,
      usesVarA_foFormulaPToA_eq_zero φ₂ v h.2, bOrA]
    simp
  | .all z φ₁, v, h => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at h
    rw [foFormulaPToA, usesVarA_all, usesVarA_foFormulaPToA_eq_zero φ₁ v h.2]
    simp [bOrA, bEqA, natCast_ne_pam' h.1]

theorem axPRawBound_sound {M : Type} [PAStructure M] [PAModel M]
    {B : ℕ} {d₀ h₀ tmpl : PAM M}
    (hdB : (B : PAM M) ≤ d₀) (hhB : (B : PAM M) ≤ h₀)
    (htp : noPredA tmpl = 1)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0)
    (ψ : FOFormulaP) (hψ : AxPRawBound B ψ) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (instPredA 0 d₀ h₀ tmpl (foFormulaPToA ψ)) := by
  rcases hψ with ⟨ψ₀, rfl, hraw⟩ | hbd
  · rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    rcases hraw with ⟨ψ₁, heq, hd₁⟩ | ⟨φ, c, d, h, _, _, huc, hcd, hch, heq⟩
    · have : ψ₀ = ψ₁ := toFormulaP_inj heq
      subst this; exact nd_cgb2_to_ndProvA hd₁
    · have hpφ : noPredA (foFormulaPToA φ : PAM M) = 1 :=
        noPredA_of_foFormulaPToA_eq_toFormulaP heq
      have hucA : usesVarA (c : PAM M) (foFormulaPToA φ) = 0 :=
        usesVarA_foFormulaPToA_eq_zero φ c huc
      have hcode : (foFormulaToA ψ₀ : PAM M) =
          fExA (c : PAM M) (fAndA (foHullPA (foFormulaPToA φ) c d h)
            (foHullBA (foFormulaPToA φ) c d)) := by
        rw [← foFormulaPToA_toFormulaP, heq, foFormulaPToA_ex, foFormulaPToA_and,
          foFormulaPToA_foHullPP, foFormulaPToA_foHullBP]
      rw [hcode]
      exact ndProvA_gb2_hull _ (c : PAM M) (d : PAM M) (h : PAM M)
        hpφ hucA (natCast_ne_pam' hcd) (natCast_ne_pam' hch)
  · exact axPRaw_sound hdB hhB htp hTmpl ψ hbd

/-! ### 5a. Pure `bisimKit` `NDP` lifts and `nd_rep_core_P` (`N = 4`) -/

private def foBisim_refl_P {Γ : List FOFormulaP} (a : ℕ) :
    NDP AxPRaw Γ (toFormulaP (foBisim a a)) :=
  liftCGB2 (kB0.refl [] a)

private def foBisim_symm_P {Γ : List FOFormulaP} {a b : ℕ}
    (h : NDP AxPRaw Γ (toFormulaP (foBisim a b))) :
    NDP AxPRaw Γ (toFormulaP (foBisim b a)) :=
  .impE (liftCGB2 (ND.impI (kB0.symm [foBisim a b] a b ND.hyp0))) h

private def foBisim_trans_P {Γ : List FOFormulaP} {a b c : ℕ}
    (h1 : NDP AxPRaw Γ (toFormulaP (foBisim a b)))
    (h2 : NDP AxPRaw Γ (toFormulaP (foBisim b c))) :
    NDP AxPRaw Γ (toFormulaP (foBisim a c)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.trans [foBisim b c,
    foBisim a b] a b c ND.hyp1 ND.hyp0)))) h1) h2

private def foBisim_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foBisim a₁ b₁)) (toFormulaP (foBisim a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.bisim_congr _ a₁ a₂ b₁ b₂ ND.hyp1 ND.hyp0)))) ha) hb

private def foMemQ_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foMemQ a₁ b₁)) (toFormulaP (foMemQ a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.memQ_congr _ a₁ a₂ b₁ b₂ ND.hyp1 ND.hyp0)))) ha) hb

private def foMemQ_intro_P {Γ : List FOFormulaP} {x y u : ℕ}
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS u y)))
    (hb : NDP AxPRaw Γ (toFormulaP (foBisim x u))) :
    NDP AxPRaw Γ (toFormulaP (foMemQ x y)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (kB0.memQ_intro _ x y u ND.hyp1 ND.hyp0)))) hm) hb

private def memQ_of_memS_P {Γ : List FOFormulaP} {x y : ℕ}
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS x y))) :
    NDP AxPRaw Γ (toFormulaP (foMemQ x y)) :=
  foMemQ_intro_P hm (foBisim_refl_P x)

private def foMemQ_elim_P {Γ : List FOFormulaP} {x y u : ℕ} {θ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree u = false) (hθ : θ.hasFree u = false)
    (hux : u ≠ x) (huy : u ≠ y)
    (hm : NDP AxPRaw Γ (toFormulaP (foMemQ x y)))
    (hbody : NDP AxPRaw ((.and (toFormulaP (foMemS u y)) (toFormulaP (foBisim x u))) :: Γ) θ) :
    NDP AxPRaw Γ θ := by
  have hlift : ND CGB2Ax [] (.imp (foMemQ x y) (.ex u (.and (foMemS u y) (foBisim x u)))) :=
    ND.impI (kB0.memQ_elim [foMemQ x y] x y u (.ex u (.and (foMemS u y) (foBisim x u)))
      (fun χ hχ ↦ by
        cases hχ with
        | head => rw [kB0.hasFree_memQ]; simp [natEq_false_of_ne hux, natEq_false_of_ne huy]
        | tail _ ht => cases ht)
      (by simp [FOFormula.hasFree, natEq_self])
      hux huy ND.hyp0 (ND.exI_same ND.hyp0))
  exact NDP.exE_free hΓ hθ (.impE (liftCGB2 hlift) hm) hbody

private theorem hasFree_foBisim (v a b : ℕ) :
    (foBisim a b).hasFree v = (natEq v a || natEq v b) :=
  kB0.hasFree_bisim v a b

private theorem hasFree_foMemQ (v a b : ℕ) :
    (foMemQ a b).hasFree v = (natEq v a || natEq v b) :=
  kB0.hasFree_memQ v a b

def repPred (a b : ℕ) : FOFormulaP := .pred 0 [a, b] (by simp)

def repBisimCongrP : FOFormulaP :=
  .all 20 (.all 21 (.all 22 (.all 23
    (.imp (toFormulaP (foBisim 20 21)) (.imp (toFormulaP (foBisim 22 23))
      (.iff (repPred 20 22) (repPred 21 23)))))))

def repHsP : FOFormulaP :=
  .all 3 (.ex 1 (.all 2 (.imp (repPred 3 2) (toFormulaP (foBisim 2 1)))))

def repRsP : FOFormulaP :=
  .ex 3 (.and (toFormulaP (foMemQ 3 0)) (repPred 3 2))

def repBodyP : FOFormulaP :=
  .all 2 (.and (.imp (toFormulaP (foMemQ 2 1)) repRsP) (.imp repRsP (toFormulaP (foMemQ 2 1))))

private def repθP (a b : ℕ) : FOFormulaP :=
  .all 2 (.imp (repPred a 2) (toFormulaP (foBisim 2 b)))

private def repψP (c : ℕ) : FOFormulaP :=
  .ex 5 (.and (toFormulaP (foMemQ 5 0)) (.ex 6 (.and (repPred 5 6) (toFormulaP (foBisim 6 c)))))

private def repHBvP : FOFormulaP :=
  .and (.all 7 (.imp (toFormulaP (foMemS 7 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9))
    (repθP 7 8)))))
    (.all 8 (.imp (toFormulaP (foMemS 8 9)) (.ex 7 (.and (toFormulaP (foMemS 7 0)) (repθP 7 8)))))

private def repHCP : FOFormulaP :=
  .and (.all 12 (.imp (.mem 12 10) (.or (.mem 12 9) (.eq 12 9))))
    (.all 11 (.iff (toFormulaP (foMemS 11 10)) (.and (toFormulaP (foMemS 11 9)) (repψP 11))))

private theorem repPred_hasFree (a b v : ℕ) :
    (repPred a b).hasFree v = (natEq v a || natEq v b) := by
  simp [repPred, FOFormulaP.hasFree]

private theorem repBisimCongrP_hasFree (v : ℕ) : repBisimCongrP.hasFree v = false := by
  by_cases h20 : v = 20
  · subst h20; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
  · by_cases h21 : v = 21
    · subst h21; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
    · by_cases h22 : v = 22
      · subst h22; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
      · by_cases h23 : v = 23
        · subst h23; simp [repBisimCongrP, FOFormulaP.hasFree, natEq_self]
        · simp [repBisimCongrP, FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' h20, FOFormulaP.natEq_false_of_ne' h21,
            FOFormulaP.natEq_false_of_ne' h22, FOFormulaP.natEq_false_of_ne' h23]

private theorem repHsP_hasFree {v : ℕ} (hv : v ≠ 0) : repHsP.hasFree v = false := by
  by_cases h3 : v = 3
  · subst h3; simp [repHsP, FOFormulaP.hasFree, natEq_self]
  · by_cases h1 : v = 1
    · subst h1; simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
    · by_cases h2 : v = 2
      · subst h2; simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
      · simp [repHsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
          toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
          FOFormulaP.natEq_false_of_ne' h3, FOFormulaP.natEq_false_of_ne' h1,
          FOFormulaP.natEq_false_of_ne' h2]

private theorem repRsP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv2 : v ≠ 2) : repRsP.hasFree v = false := by
  by_cases h3 : v = 3
  · subst h3; simp [repRsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  · simp [repRsP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemQ, repPred_hasFree,
      FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hv2,
      FOFormulaP.natEq_false_of_ne' h3]

private theorem repBodyP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv1 : v ≠ 1) : repBodyP.hasFree v = false :=
  by
  by_cases h2 : v = 2
  · subst h2; simp [repBodyP, FOFormulaP.hasFree, natEq_self]
  · simp [repBodyP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemQ, repRsP_hasFree hv0 h2,
      FOFormulaP.natEq_false_of_ne' hv1, FOFormulaP.natEq_false_of_ne' h2]

private theorem repθP_hasFree {a b v : ℕ} (hva : v ≠ a) (hvb : v ≠ b) :
    (repθP a b).hasFree v = false := by
  by_cases h2 : v = 2
  · subst h2; simp [repθP, FOFormulaP.hasFree, natEq_self]
  · simp [repθP, FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
      FOFormulaP.natEq_false_of_ne' hva, FOFormulaP.natEq_false_of_ne' hvb,
      FOFormulaP.natEq_false_of_ne' h2]

private theorem repψP_hasFree {c v : ℕ} (hv0 : v ≠ 0) (hvc : v ≠ c) : (repψP c).hasFree v = false :=
  by
  by_cases h5 : v = 5
  · subst h5; simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  · by_cases h6 : v = 6
    · subst h6; simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemQ, natEq_self]
    · simp [repψP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemQ, hasFree_foBisim, repPred_hasFree,
        FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hvc,
        FOFormulaP.natEq_false_of_ne' h5, FOFormulaP.natEq_false_of_ne' h6]

private theorem repHBvP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv9 : v ≠ 9) : repHBvP.hasFree v = false :=
  by
  by_cases h7 : v = 7
  · subst h7
    simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
      toFormulaP_hasFree, hasFree_foMemS, natEq_self]
  · by_cases h8 : v = 8
    · subst h8
      simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, natEq_self]
    · simp [repHBvP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.ex, FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, repθP_hasFree h7 h8,
        FOFormulaP.natEq_false_of_ne' hv0, FOFormulaP.natEq_false_of_ne' hv9,
        FOFormulaP.natEq_false_of_ne' h7, FOFormulaP.natEq_false_of_ne' h8]

private theorem repHCP_hasFree {v : ℕ} (hv0 : v ≠ 0) (hv9 : v ≠ 9) (hv10 : v ≠ 10) :
    repHCP.hasFree v = false := by
  by_cases h11 : v = 11
  · subst h11
    simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not,
      natEq_self]
  · by_cases h12 : v = 12
    · subst h12
      simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff,
        FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS,
          repψP_hasFree (c := 11) (v := 12) (by decide) (by decide), natEq_self]
    · simp [repHCP, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.or, FOFormulaP.iff,
        FOFormulaP.not,
        toFormulaP_hasFree, hasFree_foMemS, repψP_hasFree hv0 h11,
        FOFormulaP.natEq_false_of_ne' hv9, FOFormulaP.natEq_false_of_ne' hv10,
        FOFormulaP.natEq_false_of_ne' h11, FOFormulaP.natEq_false_of_ne' h12]

private def repPred_eqCongr {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (repPred a₁ b₁) (repPred a₂ b₂)) := by
  have h1 : NDP AxPRaw Γ (.imp (repPred a₁ b₁) (repPred a₂ b₁)) :=
    .impE (.eqPred (p := 0) [a₁, b₁] 0 a₂ (by simp) (by simp)) ha
  have h2 : NDP AxPRaw Γ (.imp (repPred a₂ b₁) (repPred a₂ b₂)) :=
    .impE (.eqPred (p := 0) [a₂, b₁] 1 b₂ (by simp) (by simp)) hb
  have h3 : NDP AxPRaw Γ (.imp (repPred a₂ b₂) (repPred a₂ b₁)) :=
    .impE (.eqPred (p := 0) [a₂, b₂] 1 b₁ (by simp) (by simp)) (NDP.eqSymm hb)
  have h4 : NDP AxPRaw Γ (.imp (repPred a₂ b₁) (repPred a₁ b₁)) :=
    .impE (.eqPred (p := 0) [a₂, b₁] 0 a₁ (by simp) (by simp)) (NDP.eqSymm ha)
  exact NDP.iffI
    (.impI (.impE (NDP.weaken1 h2) (.impE (NDP.weaken1 h1) NDP.hyp0)))
    (.impI (.impE (NDP.weaken1 h4) (.impE (NDP.weaken1 h3) NDP.hyp0)))

private def repPred_bisimCongr {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha1 : a₁ < 20) (ha2 : a₂ < 20) (hb1 : b₁ < 20) (hb2 : b₂ < 20)
    (hB : NDP AxPRaw Γ repBisimCongrP)
    (ha : NDP AxPRaw Γ (toFormulaP (foBisim a₁ a₂)))
    (hb : NDP AxPRaw Γ (toFormulaP (foBisim b₁ b₂))) :
    NDP AxPRaw Γ (.iff (repPred a₁ b₁) (repPred a₂ b₂)) := by
  have s1 : NDP AxPRaw Γ (.all 21 (.all 22 (.all 23
      (.imp (toFormulaP (foBisim a₁ 21)) (.imp (toFormulaP (foBisim 22 23))
        (.iff (repPred a₁ 22) (repPred 21 23))))))) :=
    allE_via_eq_P (x := 20) (y := a₁)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₁)])
        (allCongr_free_P
          (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₁)])
          (allCongr_free_P
            (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₁)])
            (NDP.impCongr (foBisim_congrP NDP.hyp0 (.eqRefl 21))
              (NDP.impCongr (NDP.iffRefl _)
                (Hull.iffCongrG (repPred_eqCongr NDP.hyp0 (.eqRefl 22)) (NDP.iffRefl _))))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 20 ≠ a₁)])
      hB
  have s2 : NDP AxPRaw Γ (.all 22 (.all 23
      (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim 22 23))
        (.iff (repPred a₁ 22) (repPred a₂ 23)))))) :=
    allE_via_eq_P (x := 21) (y := a₂)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₂)])
        (allCongr_free_P
          (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₂)])
          (NDP.impCongr (foBisim_congrP (.eqRefl a₁) NDP.hyp0)
            (NDP.impCongr (NDP.iffRefl _)
              (Hull.iffCongrG (NDP.iffRefl _) (repPred_eqCongr NDP.hyp0 (.eqRefl 23))))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 21 ≠ a₂)])
      s1
  have s3 : NDP AxPRaw Γ (.all 23
      (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim b₁ 23))
        (.iff (repPred a₁ b₁) (repPred a₂ 23))))) :=
    allE_via_eq_P (x := 22) (y := b₁)
      (.impI (allCongr_free_P
        (by simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₁)])
        (NDP.impCongr (NDP.iffRefl _)
          (NDP.impCongr (foBisim_congrP NDP.hyp0 (.eqRefl 23))
            (Hull.iffCongrG (repPred_eqCongr (.eqRefl a₁) NDP.hyp0) (NDP.iffRefl _))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ a₂),
            FOFormulaP.natEq_false_of_ne' (by omega : 22 ≠ b₁)])
      s2
  have s4 : NDP AxPRaw Γ (.imp (toFormulaP (foBisim a₁ a₂)) (.imp (toFormulaP (foBisim b₁ b₂))
      (.iff (repPred a₁ b₁) (repPred a₂ b₂)))) :=
    allE_via_eq_P (x := 23) (y := b₂)
      (.impI (NDP.impCongr (NDP.iffRefl _)
        (NDP.impCongr (foBisim_congrP (.eqRefl b₁) NDP.hyp0)
          (Hull.iffCongrG (NDP.iffRefl _) (repPred_eqCongr (.eqRefl a₂) NDP.hyp0)))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foBisim, repPred_hasFree,
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ a₂),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₁),
            FOFormulaP.natEq_false_of_ne' (by omega : 23 ≠ b₂)])
      s3
  exact .impE (.impE s4 ha) hb

private def fam2_repθP : Fam2P repθP 7 where
  free a b v _ _ _ hva hvb := repθP_hasFree hva hvb
  congr a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ :=
    .impI (.impI (allCongr_free_P (by
        simp [FOFormulaP.hasFree,
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ a₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ a₂),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ b₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 2 ≠ b₂)])
      (NDP.impCongr (repPred_eqCongr NDP.hyp1 (.eqRefl 2))
        (foBisim_congrP (.eqRefl 2) NDP.hyp0))))
  pred0 a b := by simp [repθP, repPred, FOFormulaP.onlyPred0]

private def fam1_repψP : Fam1P repψP 7 where
  free a v _ hv hav := repψP_hasFree (by omega) (Ne.symm hav)
  congr a₁ a₂ ha₁ ha₂ :=
    .impI (exCongr_free_P (by
        simp [FOFormulaP.hasFree,
          FOFormulaP.natEq_false_of_ne' (by omega : 5 ≠ a₁),
          FOFormulaP.natEq_false_of_ne' (by omega : 5 ≠ a₂)])
      (Hull.andCongrG (NDP.iffRefl _)
        (exCongr_free_P (by
            simp [FOFormulaP.hasFree,
              FOFormulaP.natEq_false_of_ne' (by omega : 6 ≠ a₁),
              FOFormulaP.natEq_false_of_ne' (by omega : 6 ≠ a₂)])
          (Hull.andCongrG (NDP.iffRefl _) (foBisim_congrP (.eqRefl 6) NDP.hyp0)))))
  pred0 a := by simp [repψP, repPred, FOFormulaP.onlyPred0]

local macro "rfr" : tactic =>
  `(tactic| simp (disch := decide) [List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
    FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, natEq_self, FOFormulaP.natEq_false_of_ne',
    toFormulaP_hasFree, hasFree_foMemS, hasFree_foSingM, hasFree_foBisim, hasFree_foMemQ,
    repPred_hasFree, repBisimCongrP_hasFree, repHsP_hasFree, repRsP_hasFree, repBodyP_hasFree,
    repθP_hasFree, repψP_hasFree, repHBvP_hasFree, repHCP_hasFree])

private def nd_rep_core_P :
    NDP AxPRaw [] (.imp repBisimCongrP (.imp repHsP (.ex 1 repBodyP))) := by
  have hCat : ∀ (Δ : List FOFormulaP) (c : ℕ), repHCP ∈ Δ → c ≠ 11 → 7 ≤ c →
      NDP AxPRaw Δ (.iff (toFormulaP (foMemS c 10)) (.and (toFormulaP (foMemS c 9)) (repψP c))) :=
        by
    intro Δ c hmem hc11 hc7
    exact allE_via_eq_P (x := 11) (y := c)
      (φ := .iff (toFormulaP (foMemS 11 10)) (.and (toFormulaP (foMemS 11 9)) (repψP 11)))
      (.impI (Hull.iffCongrG (foMemS_congrP NDP.hyp0 (.eqRefl 10))
        (Hull.andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl 9))
          (.impE (NDP.weakenNil (fam1_repψP.congr 11 c (by decide) hc7)) NDP.hyp0))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foMemS, repψP_hasFree (by decide) (Ne.symm hc11),
            FOFormulaP.natEq_false_of_ne' (Ne.symm hc11)])
      (NDP.andER (NDP.hyp hmem))
  have hc1at : ∀ (Δ : List FOFormulaP) (a : ℕ), repHBvP ∈ Δ → a ≠ 7 → a ≠ 8 → 7 ≤ a →
      NDP AxPRaw Δ (.imp (toFormulaP (foMemS a 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9))
        (repθP a 8)))) := by
    intro Δ a hmem ha7 ha8 haK
    exact allE_via_eq_P (x := 7) (y := a)
      (φ := .imp (toFormulaP (foMemS 7 0)) (.ex 8 (.and (toFormulaP (foMemS 8 9)) (repθP 7 8))))
      (.impI (NDP.impCongr (foMemS_congrP NDP.hyp0 (.eqRefl 0))
        (exCongr_free_P (by simp [FOFormulaP.hasFree,
              FOFormulaP.natEq_false_of_ne' (Ne.symm ha8)])
          (Hull.andCongrG (NDP.iffRefl _)
            (.impE (.impE (NDP.weakenNil (fam2_repθP.congr 7 a 8 8 (by decide) haK (by decide)
              (by decide)))
              NDP.hyp0) (.eqRefl 8))))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
            toFormulaP_hasFree, hasFree_foMemS,
              repθP_hasFree (Ne.symm ha7) (by decide : (7 : ℕ) ≠ 8),
            FOFormulaP.natEq_false_of_ne' (Ne.symm ha7)])
      (NDP.andEL (NDP.hyp hmem))
  refine .impI (.impI ?_)
  -- totality
  have htot : NDP AxPRaw [repHsP, repBisimCongrP]
      (.all 7 (.imp (toFormulaP (foMemS 7 0)) (.ex 8 (repθP 7 8)))) := by
    refine NDP.allI_free (by rfr) (.impI ?_)
    have h1 : NDP AxPRaw [toFormulaP (foMemS 7 0), repHsP, repBisimCongrP]
        (.ex 1 (.all 2 (.imp (repPred 7 2) (toFormulaP (foBisim 2 1))))) :=
      allE_via_eq_P (x := 3) (y := 7)
        (.impI (exCongr_free_P (by rfr) (allCongr_free_P (by rfr)
          (NDP.impCongr (repPred_eqCongr NDP.hyp0 (.eqRefl 2)) (NDP.iffRefl _)))))
        (by rfr) NDP.hyp1
    refine NDP.exE_free (by rfr) (by rfr) h1 ?_
    exact exI_via_eq_P (x := 8) (y := 1)
      (.impI (allCongr_free_P (by rfr) (NDP.impCongr (NDP.iffRefl _) (foBisim_congrP
        (.eqRefl 2) NDP.hyp0))))
      (by rfr) NDP.hyp0
  -- collection (`Bv = 9, A = 0, u = 7, y = 8`)
  have hcoll := NDP.impE (kit_coll_P [repHsP, repBisimCongrP] repθP 7 9 0 7 8 fam2_repθP
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) htot
  refine NDP.exE_free (φ := repHBvP) (by rfr) (by rfr) hcoll ?_
  -- separation (`B = 10, A = 9, z = 11, u = 12`)
  have hsep := kit_sep_P [repHBvP, repHsP, repBisimCongrP] repψP 7 10 9 11 12 fam1_repψP
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine NDP.exE_free (φ := repHCP) (by rfr) (by rfr) hsep ?_
  -- witness `1 := 10`
  refine exI_via_eq_P (x := 1) (y := 10)
    (.impI (allCongr_free_P (by rfr) (Hull.andCongrG
      (NDP.impCongr (foMemQ_congrP (.eqRefl 2) NDP.hyp0) (NDP.iffRefl _))
      (NDP.impCongr (NDP.iffRefl _) (foMemQ_congrP (.eqRefl 2) NDP.hyp0)))))
    (by rfr) ?_
  refine NDP.allI_free (by rfr) (NDP.andI (.impI ?_) (.impI ?_))
  · -- forward: `2 ∈Q 10 → ∃3 (3 ∈Q 0 ∧ P(3, 2))`
    refine foMemQ_elim_P (x := 2) (y := 10) (u := 13) (by rfr) (by rfr) (by decide)
      (by decide) NDP.hyp0 ?_
    refine NDP.cut (.impE (NDP.iffEL (hCat _ 13 (by simp) (by decide) (by decide)))
      (NDP.andEL NDP.hyp0)) ?_
    refine NDP.exE_free (x := 5) (by rfr) (by rfr) (NDP.andER NDP.hyp0) ?_
    refine NDP.exE_free (x := 6) (by rfr) (by rfr) (NDP.andER NDP.hyp0) ?_
    refine NDP.cut (foBisim_trans_P (NDP.andER NDP.hyp0) (foBisim_symm_P (NDP.andER NDP.hyp3))) ?_
    have hP52 : NDP AxPRaw [toFormulaP (foBisim 6 2),
        .and (repPred 5 6) (toFormulaP (foBisim 6 13)),
        .and (toFormulaP (foMemQ 5 0)) (.ex 6 (.and (repPred 5 6) (toFormulaP (foBisim 6 13)))),
        .and (toFormulaP (foMemS 13 9)) (repψP 13),
        .and (toFormulaP (foMemS 13 10)) (toFormulaP (foBisim 2 13)),
        toFormulaP (foMemQ 2 10), repHCP, repHBvP, repHsP, repBisimCongrP] (repPred 5 2) :=
      .impE (NDP.iffEL (repPred_bisimCongr (by decide) (by decide) (by decide) (by decide)
        (NDP.hyp (by simp)) (foBisim_refl_P 5) NDP.hyp0)) (NDP.andEL NDP.hyp1)
    exact exI_via_eq_P (x := 3) (y := 5)
      (.impI (Hull.andCongrG (foMemQ_congrP NDP.hyp0 (.eqRefl 0)) (repPred_eqCongr NDP.hyp0
        (.eqRefl 2))))
      (by rfr) (NDP.andI (NDP.andEL NDP.hyp2) hP52)
  · -- backward: `∃3 (3 ∈Q 0 ∧ P(3, 2)) → 2 ∈Q 10`
    refine NDP.exE_free (x := 3) (by rfr) (by rfr) NDP.hyp0 ?_
    refine foMemQ_elim_P (x := 3) (y := 0) (u := 14) (by rfr) (by rfr) (by decide) (by decide)
      (NDP.andEL NDP.hyp0) ?_
    have hP142 : NDP AxPRaw [.and (toFormulaP (foMemS 14 0)) (toFormulaP (foBisim 3 14)),
        .and (toFormulaP (foMemQ 3 0)) (repPred 3 2), repRsP,
        repHCP, repHBvP, repHsP, repBisimCongrP] (repPred 14 2) :=
      .impE (NDP.iffEL (repPred_bisimCongr (by decide) (by decide) (by decide) (by decide)
        (NDP.hyp (by simp)) (NDP.andER NDP.hyp0) (foBisim_refl_P 2))) (NDP.andER NDP.hyp1)
    refine NDP.cut hP142 ?_
    refine NDP.exE_free (x := 8) (by rfr) (by rfr)
      (.impE (hc1at _ 14 (by simp) (by decide) (by decide) (by decide)) (NDP.andEL NDP.hyp1)) ?_
    refine NDP.cut (.impE (NDP.allE_same_any (x := 2) (NDP.andER NDP.hyp0)) NDP.hyp1) ?_
    refine foMemQ_intro_P (u := 8) ?_ NDP.hyp0
    refine .impE (NDP.iffER (hCat _ 8 (by simp) (by decide) (by decide))) (NDP.andI
      (NDP.andEL NDP.hyp1) ?_)
    refine exI_via_eq_P (x := 5) (y := 14)
      (.impI (Hull.andCongrG (foMemQ_congrP NDP.hyp0 (.eqRefl 0))
        (exCongr_free_P (by rfr) (Hull.andCongrG (repPred_eqCongr NDP.hyp0 (.eqRefl 6))
          (NDP.iffRefl _)))))
      (by rfr) (NDP.andI (memQ_of_memS_P (NDP.andEL NDP.hyp3)) ?_)
    exact exI_via_eq_P (x := 6) (y := 2)
      (.impI (Hull.andCongrG (repPred_eqCongr (.eqRefl 14) NDP.hyp0) (foBisim_congrP NDP.hyp0
        (.eqRefl 8))))
      (by rfr) (NDP.andI NDP.hyp2 NDP.hyp0)

theorem nd_rep_core_P_nonempty :
    Nonempty (NDP AxPRaw [] (.imp repBisimCongrP (.imp repHsP (.ex 1 repBodyP)))) :=
  ⟨nd_rep_core_P⟩

end RepCoreP

end OpenTuring.Theory.ZF.ORear.Internal
