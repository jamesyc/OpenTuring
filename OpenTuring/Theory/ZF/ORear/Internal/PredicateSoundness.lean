/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.BisimulationLift

/-! Soundness of predicate deduction and derived hull rules. -/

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

section RepP

open OpenTuring.Theory.ZF.ORear.Internal.Hull

namespace Hull

def FOFormulaP.onlyPred0 : FOFormulaP → Bool
  | .bot => true
  | .eq _ _ => true
  | .mem _ _ => true
  | .pred p _ _ => decide (p = 0)
  | .imp φ ψ => φ.onlyPred0 && ψ.onlyPred0
  | .all _ φ => φ.onlyPred0

@[simp] theorem FOFormulaP.onlyPred0_toFormulaP :
    ∀ φ : FOFormula, (toFormulaP φ).onlyPred0 = true
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ =>
    by simp [toFormulaP, FOFormulaP.onlyPred0, onlyPred0_toFormulaP φ, onlyPred0_toFormulaP ψ]
  | .all _ φ => by simp [toFormulaP, FOFormulaP.onlyPred0, onlyPred0_toFormulaP φ]

@[simp] theorem FOFormulaP.onlyPred0_not (φ : FOFormulaP) : φ.not.onlyPred0 = φ.onlyPred0 := by
  simp [FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_and (φ ψ : FOFormulaP) :
    (φ.and ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.and, FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_or (φ ψ : FOFormulaP) :
    (φ.or ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.or, FOFormulaP.not, FOFormulaP.onlyPred0]

@[simp] theorem FOFormulaP.onlyPred0_iff (φ ψ : FOFormulaP) :
    (φ.iff ψ).onlyPred0 = (φ.onlyPred0 && ψ.onlyPred0) := by
  simp [FOFormulaP.iff, FOFormulaP.and, FOFormulaP.not, FOFormulaP.onlyPred0, Bool.and_comm]

@[simp] theorem FOFormulaP.onlyPred0_ex (x : ℕ) (φ : FOFormulaP) :
    (φ.ex x).onlyPred0 = φ.onlyPred0 := by
  simp [FOFormulaP.ex, FOFormulaP.not, FOFormulaP.onlyPred0]

end Hull

def foSubP (c d h : ℕ) : FOFormulaP := .all c (.imp (.mem c h) (.mem c d))

def foHullBP (φ : FOFormulaP) (c d : ℕ) : FOFormulaP :=
  .all d (.imp φ (.not (.all d (.imp φ (.not (.mem d c))))))

def foHullSP (φ : FOFormulaP) (c d h : ℕ) : FOFormulaP :=
  .all h (.imp (foSubP c d h) (foHullBP φ c d))

def foHullPP (φ : FOFormulaP) (c d h : ℕ) : FOFormulaP :=
  .all d (.imp (.all h (.imp (foHullSP φ c d h) (.not φ))) (.not (.mem d c)))

@[simp] theorem foSubP_onlyPred0 (c d h : ℕ) : (foSubP c d h).onlyPred0 = true := rfl
@[simp] theorem foHullBP_onlyPred0 (φ : FOFormulaP) (c d : ℕ) :
    (foHullBP φ c d).onlyPred0 = φ.onlyPred0 := by
  simp [foHullBP, FOFormulaP.onlyPred0, Bool.and_self]
@[simp] theorem foHullSP_onlyPred0 (φ : FOFormulaP) (c d h : ℕ) :
    (foHullSP φ c d h).onlyPred0 = φ.onlyPred0 := by
  simp [foHullSP, FOFormulaP.onlyPred0]
@[simp] theorem foHullPP_onlyPred0 (φ : FOFormulaP) (c d h : ℕ) :
    (foHullPP φ c d h).onlyPred0 = φ.onlyPred0 := by
  simp [foHullPP, FOFormulaP.onlyPred0, Bool.and_self]

def AxPRaw (ψ : FOFormulaP) : Prop :=
  (∃ ψ₀ : FOFormula, ψ = toFormulaP ψ₀ ∧ ND CGB2Ax [] ψ₀) ∨
  (∃ (φ : FOFormulaP) (c d h : ℕ), φ.onlyPred0 = true ∧ φ.predLenOK = true ∧
    φ.usesVar c = false ∧ c ≠ d ∧ c ≠ h ∧
    ψ = .ex c (.and (foHullPP φ c d h) (foHullBP φ c d)))

namespace Hull

def NDP.noPure {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Bool
  | _, _, .ax _ => true
  | _, _, .hyp _ => true
  | _, _, .weaken _ d => d.noPure
  | _, _, .impI d => d.noPure
  | _, _, .impE d1 d2 => d1.noPure && d2.noPure
  | _, _, .efq _ d => d.noPure
  | _, _, .dne d => d.noPure
  | _, _, .allI _ d => d.noPure
  | _, _, .allE _ _ d => d.noPure
  | _, _, .allDist d => d.noPure
  | _, _, .eqRefl _ => true
  | _, _, .eqTrans _ _ _ => true
  | _, _, .eqMemL _ _ _ => true
  | _, _, .eqMemR _ _ _ => true
  | _, _, .eqPred _ _ _ _ _ => true
  | _, _, .ofPure _ _ => false

def NDP.restrictBound {Ax : FOFormulaP → Prop} :
    ∀ {Γ φ} (d : NDP Ax Γ φ) (B : ℕ), d.varBound ≤ B → d.noPure = true →
      NDP (fun ψ ↦ Ax ψ ∧ ψ.freshVar ≤ B) Γ φ
  | _, _, .ax h, _, hB, _ => .ax ⟨h, le_trans (le_max_left _ _) hB⟩
  | _, _, .hyp h, _, _, _ => .hyp h
  | _, _, .weaken ψ d, B, hB, hnp =>
    .weaken ψ (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .impI d, B, hB, hnp => .impI (d.restrictBound B hB hnp)
  | _, _, .impE d1 d2, B, hB, hnp => by
    simp only [NDP.varBound, max_le_iff] at hB
    simp only [NDP.noPure, Bool.and_eq_true] at hnp
    exact .impE (d1.restrictBound B hB.1 hnp.1) (d2.restrictBound B hB.2 hnp.2)
  | _, _, .efq φ d, B, hB, hnp =>
    .efq φ (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .dne d, B, hB, hnp => .dne (d.restrictBound B hB hnp)
  | _, _, .allI hfr d, B, hB, hnp =>
    .allI hfr (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .allE hbx hby d, B, hB, hnp =>
    .allE hbx hby (d.restrictBound B (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
      hnp)
  | _, _, .allDist d, B, hB, hnp =>
    .allDist (d.restrictBound B (le_trans (le_max_right _ _) hB) hnp)
  | _, _, .eqRefl x, _, _, _ => .eqRefl x
  | _, _, .eqTrans x y z, _, _, _ => .eqTrans x y z
  | _, _, .eqMemL x y z, _, _, _ => .eqMemL x y z
  | _, _, .eqMemR x y z, _, _, _ => .eqMemR x y z
  | _, _, .eqPred xs idx y hidx hok, _, _, _ => .eqPred xs idx y hidx hok
  | _, _, .ofPure _ _, _, _, hnp => by simp [NDP.noPure] at hnp

end Hull

section Soundness

variable {M : Type} [PAStructure M] [PAModel M]

private theorem foFormulaPToA_not (φ : FOFormulaP) :
    (foFormulaPToA φ.not : PAM M) = fNegA (foFormulaPToA φ) := rfl

theorem foFormulaPToA_and (φ ψ : FOFormulaP) :
    (foFormulaPToA (φ.and ψ) : PAM M) = fAndA (foFormulaPToA φ) (foFormulaPToA ψ) := rfl

theorem foFormulaPToA_ex (x : ℕ) (φ : FOFormulaP) :
    (foFormulaPToA (φ.ex x) : PAM M) = fExA (x : PAM M) (foFormulaPToA φ) := rfl

private theorem foFormulaPToA_foSubP (c d h : ℕ) :
    (foFormulaPToA (foSubP c d h) : PAM M) = foSubA (c : PAM M) (d : PAM M) (h : PAM M) := rfl

theorem foFormulaPToA_foHullBP (φ : FOFormulaP) (c d : ℕ) :
    (foFormulaPToA (foHullBP φ c d) : PAM M) = foHullBA (foFormulaPToA φ) (c : PAM M) (d : PAM M) :=
      rfl

private theorem foFormulaPToA_foHullSP (φ : FOFormulaP) (c d h : ℕ) :
    (foFormulaPToA (foHullSP φ c d h) : PAM M) =
      foHullSA (foFormulaPToA φ) (c : PAM M) (d : PAM M) (h : PAM M) := rfl

theorem foFormulaPToA_foHullPP (φ : FOFormulaP) (c d h : ℕ) :
    (foFormulaPToA (foHullPP φ c d h) : PAM M) =
      foHullPA (foFormulaPToA φ) (c : PAM M) (d : PAM M) (h : PAM M) := rfl

private theorem instPredA_foSubA (pIdx d₀ h₀ tmpl c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foSubA c d h) = foSubA c d h := by
  simp only [foSubA, instPredA_all, instPredA_imp, instPredA_mem]

private theorem instPredA_foHullBA (pIdx d₀ h₀ tmpl φ c d : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullBA φ c d) = foHullBA (instPredA pIdx d₀ h₀ tmpl φ) c d := by
  simp only [foHullBA, instPredA_all, instPredA_imp, instPredA_neg, instPredA_mem]

private theorem instPredA_foHullSA (pIdx d₀ h₀ tmpl φ c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullSA φ c d h) = foHullSA (instPredA pIdx d₀ h₀ tmpl φ) c d h :=
      by
  simp only [foHullSA, instPredA_all, instPredA_imp, instPredA_foSubA, instPredA_foHullBA]

private theorem instPredA_foHullPA (pIdx d₀ h₀ tmpl φ c d h : PAM M) :
    instPredA pIdx d₀ h₀ tmpl (foHullPA φ c d h) = foHullPA (instPredA pIdx d₀ h₀ tmpl φ) c d h :=
      by
  simp only [foHullPA, instPredA_all, instPredA_imp, instPredA_foHullSA, instPredA_neg,
    instPredA_mem]

private theorem noPredA_subst2A {d h x y φ : PAM M} (hp : noPredA φ = 1) :
    noPredA (subst2A d h x y φ) = 1 :=
  noPredA_substA (noPredA_substA (noPredA_substA hp))

theorem usesVarA_subst2A_zero {v d h x y φ : PAM M}
    (hvd : v ≠ d) (hvh : v ≠ h) (hvx : v ≠ x) (hvy : v ≠ y) (hvf : usesVarA v φ = 0) :
    usesVarA v (subst2A d h x y φ) = 0 := by
  dsimp only [subst2A]
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  by_cases hvz : v = z
  · have hfz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
    have hbz : hasBoundA z (substA d x (substA h z φ)) = 0 := by
      rw [hasBoundA_substA, hasBoundA_substA]
      exact hasBoundA_eq_zero_of_usesVarA hfz
    have hzy : z ≠ y := ne_of_gt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
      (lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)))
    rw [hvz]
    exact usesVarA_substA_self hzy hbz
  · rw [usesVarA_substA_ne hvz hvy, usesVarA_substA_ne hvd hvx, usesVarA_substA_ne hvh hvz]
    exact hvf

private theorem noPredA_instPredA_foFormulaPToA {d₀ h₀ tmpl : PAM M} (ht : noPredA tmpl = 1) :
    ∀ φ : FOFormulaP, φ.onlyPred0 = true → φ.predLenOK = true →
      noPredA (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 1
  | .bot, _, _ => by rw [foFormulaPToA, instPredA_bot, noPredA_bot]
  | .eq _ _, _, _ => by rw [foFormulaPToA, instPredA_eq, noPredA_eq]
  | .mem _ _, _, _ => by rw [foFormulaPToA, instPredA_mem, noPredA_mem]
  | .pred p xs hok, hp0, _ => by
    simp only [FOFormulaP.onlyPred0, decide_eq_true_eq] at hp0
    subst hp0
    rw [foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
    exact noPredA_subst2A ht
  | .imp φ ψ, hp0, hok => by
    simp only [FOFormulaP.onlyPred0, Bool.and_eq_true] at hp0
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at hok
    rw [foFormulaPToA, instPredA_imp, noPredA_imp, bAndA_eq_one_iff]
    exact ⟨by rw [noPredA_instPredA_foFormulaPToA ht φ hp0.1 hok.1]; exact one_ne_zero_pam,
           by rw [noPredA_instPredA_foFormulaPToA ht ψ hp0.2 hok.2]; exact one_ne_zero_pam⟩
  | .all x φ, hp0, hok => by
    rw [foFormulaPToA, instPredA_all, noPredA_all]
    exact noPredA_instPredA_foFormulaPToA ht φ hp0 hok

theorem natCast_ne_pam' {a b : ℕ} (h : a ≠ b) : (a : PAM M) ≠ (b : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

private theorem listUsesVar_eq_false_getElem {v : ℕ} :
    ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
      FOFormulaP.listUsesVar v xs = false → xs[i]'hi ≠ v
  | [], _, hi, _ => by simp at hi
  | a :: xs, 0, _, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff,
      FOFormulaP.natEq_eq_false_iff] at h
    exact Ne.symm h.1
  | _ :: xs, i + 1, hi, h => by
    simp only [FOFormulaP.listUsesVar_cons, Bool.or_eq_false_iff] at h
    exact listUsesVar_eq_false_getElem xs i (Nat.lt_of_succ_lt_succ hi) h.2

private theorem usesVarA_instPredA_foFormulaPToA {d₀ h₀ tmpl : PAM M} {v : ℕ}
    (hvd : (v : PAM M) ≠ d₀) (hvh : (v : PAM M) ≠ h₀) (hvt : usesVarA (v : PAM M) tmpl = 0) :
    ∀ φ : FOFormulaP, φ.onlyPred0 = true → φ.predLenOK = true → φ.usesVar v = false →
      usesVarA (v : PAM M) (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 0
  | .bot, _, _, _ => by rw [foFormulaPToA, instPredA_bot, usesVarA_bot]
  | .eq a b, _, _, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_eq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1, natCast_ne_pam' hu.2⟩
  | .mem a b, _, _, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_mem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1, natCast_ne_pam' hu.2⟩
  | .pred p xs hok, hp0, _, hu => by
    simp only [FOFormulaP.onlyPred0, decide_eq_true_eq] at hp0
    subst hp0
    simp only [FOFormulaP.usesVar] at hu
    have h0len : 0 < xs.length := by omega
    have h1len : 1 < xs.length := by omega
    have hne0 : (v : PAM M) ≠ ((xs[0]'h0len : ℕ) : PAM M) :=
      natCast_ne_pam' (Ne.symm (listUsesVar_eq_false_getElem xs 0 h0len hu))
    have hne1 : (v : PAM M) ≠ ((xs[1]'h1len : ℕ) : PAM M) :=
      natCast_ne_pam' (Ne.symm (listUsesVar_eq_false_getElem xs 1 h1len hu))
    rw [foFormulaPToA, instPredA_pred, Nat.cast_zero, ite_eq_left rfl]
    rw [show (0 : PAM M) = ((0 : ℕ) : PAM M) from Nat.cast_zero.symm,
      fListGetA_listNatToA xs 0 h0len]
    rw [show (1 : PAM M) = ((1 : ℕ) : PAM M) from Nat.cast_one.symm,
      fListGetA_listNatToA xs 1 h1len]
    exact usesVarA_subst2A_zero hvd hvh hne0 hne1 hvt
  | .imp φ ψ, hp0, hok, hu => by
    simp only [FOFormulaP.onlyPred0, Bool.and_eq_true] at hp0
    simp only [FOFormulaP.predLenOK, Bool.and_eq_true] at hok
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_imp, usesVarA_imp, bOrA_zero_iff]
    exact ⟨usesVarA_instPredA_foFormulaPToA hvd hvh hvt φ hp0.1 hok.1 hu.1,
           usesVarA_instPredA_foFormulaPToA hvd hvh hvt ψ hp0.2 hok.2 hu.2⟩
  | .all x φ, hp0, hok, hu => by
    simp only [FOFormulaP.usesVar, Bool.or_eq_false_iff, FOFormulaP.natEq_eq_false_iff] at hu
    rw [foFormulaPToA, instPredA_all, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff]
    exact ⟨natCast_ne_pam' hu.1,
           usesVarA_instPredA_foFormulaPToA hvd hvh hvt φ hp0 hok hu.2⟩

theorem axPRaw_sound {B : ℕ} {d₀ h₀ tmpl : PAM M}
    (hdB : (B : PAM M) ≤ d₀) (hhB : (B : PAM M) ≤ h₀)
    (htp : noPredA tmpl = 1)
    (hTmpl : ∀ w : PAM M, w < (B : PAM M) → w ≠ d₀ → w ≠ h₀ → usesVarA w tmpl = 0)
    (ψ : FOFormulaP) (hψ : AxPRaw ψ ∧ ψ.freshVar ≤ B) :
    NDProvA (CGB2AxNoPredA (M := M)) 0 (instPredA 0 d₀ h₀ tmpl (foFormulaPToA ψ)) := by
  rcases hψ with ⟨⟨ψ₀, rfl, hd₀⟩ | ⟨φ, c, d, h, hp0, hok, huc, hcd, hch, rfl⟩, hfr⟩
  · rw [foFormulaPToA_toFormulaP, instPredA_foFormulaToA]
    exact nd_cgb2_to_ndProvA hd₀
  · have hcB : c < B := by
      simp only [FOFormulaP.ex, FOFormulaP.not, FOFormulaP.freshVar] at hfr
      omega
    have hcB' : (c : PAM M) < (B : PAM M) := natCast_lt_iff.mpr hcB
    have hcd₀ : (c : PAM M) ≠ d₀ := ne_of_lt (lt_of_lt_of_le hcB' hdB)
    have hch₀ : (c : PAM M) ≠ h₀ := ne_of_lt (lt_of_lt_of_le hcB' hhB)
    have hct : usesVarA (c : PAM M) tmpl = 0 := hTmpl (c : PAM M) hcB' hcd₀ hch₀
    have hpΦ : noPredA (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 1 :=
      noPredA_instPredA_foFormulaPToA htp φ hp0 hok
    have hucΦ : usesVarA (c : PAM M) (instPredA 0 d₀ h₀ tmpl (foFormulaPToA φ)) = 0 :=
      usesVarA_instPredA_foFormulaPToA hcd₀ hch₀ hct φ hp0 hok huc
    simp only [foFormulaPToA_ex, foFormulaPToA_and, foFormulaPToA_foHullPP, foFormulaPToA_foHullBP,
      instPredA_ex, instPredA_and, instPredA_foHullPA, instPredA_foHullBA]
    exact ndProvA_gb2_hull _ (c : PAM M) (d : PAM M) (h : PAM M)
      hpΦ hucΦ (natCast_ne_pam' hcd) (natCast_ne_pam' hch)

end Soundness

/-! ### 3a. `NDP` Derived Quantifier, Pure-`CGB2Ax` Lift, and Hull Helpers -/

section HullPHelpers

def allE_via_eq_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (hall : NDP Ax Γ (.all x φ)) : NDP Ax Γ ψ := by
  by_cases hxy : x = y
  · subst hxy
    exact .impE (NDP.iffEL (.impE (NDP.weakenNil heq) (.eqRefl x))) (NDP.allE_same_any hall)
  · have hclosed : NDP Ax [] (.imp (.all x φ) ψ) := by
      refine .impI (NDP.byContra ?_)
      have hall_neg : NDP Ax [.not ψ, .all x φ] (.all x (.not (.eq x y))) := by
        refine NDP.allI_free (fun χ hχ ↦ ?_) (NDP.notI ?_)
        · cases hχ with
          | head => simp only [FOFormulaP.not, FOFormulaP.hasFree, hψ, Bool.or_false]
          | tail _ ht => cases ht with
            | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
            | tail _ ht2 => cases ht2
        · have hφ : NDP Ax [.eq x y, .not ψ, .all x φ] φ := NDP.allE_same_any NDP.hyp2
          have hiff : NDP Ax [.eq x y, .not ψ, .all x φ] (.iff φ ψ) :=
            .impE (NDP.weakenNil heq) NDP.hyp0
          exact NDP.notE NDP.hyp1 (.impE (NDP.iffEL hiff) hφ)
      have hne : NDP Ax [.not ψ, .all x φ] (.not (.eq y y)) := by
        have he := NDP.allE (x := x) (y := y)
          (by simp [FOFormulaP.not, FOFormulaP.hasBound])
          (by simp [FOFormulaP.not, FOFormulaP.hasBound]) hall_neg
        simpa only [FOFormulaP.not, FOFormulaP.subst, ↓reduceIte,
          ite_eq_right (Ne.symm hxy)] using he
      exact NDP.notE hne (.eqRefl y)
    exact .impE (NDP.weakenNil hclosed) hall

def exI_via_eq_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ : ψ.hasFree x = false)
    (h : NDP Ax Γ ψ) : NDP Ax Γ (.ex x φ) :=
  NDP.notI (NDP.notE
    (allE_via_eq_P (NDP.impI (NDP.notCongr (.impE (NDP.weakenNil heq) NDP.hyp0)))
      (by simp only [FOFormulaP.not, FOFormulaP.hasFree, hψ, Bool.or_false]) NDP.hyp0)
    (NDP.weaken1 h))

private def allE_any_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ_eq : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (hall : NDP Ax Γ (.all x φ)) : NDP Ax Γ ψ := by
  by_cases hxy : x = y
  · rw [← hψ_eq hxy]; exact NDP.allE_same_any hall
  · exact allE_via_eq_P heq (hψ_ne hxy) hall

private def exI_any_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x y : ℕ} {φ ψ : FOFormulaP}
    (heq : NDP Ax [] (.imp (.eq x y) (.iff φ ψ)))
    (hψ_eq : x = y → φ = ψ)
    (hψ_ne : x ≠ y → ψ.hasFree x = false)
    (h : NDP Ax Γ ψ) : NDP Ax Γ (.ex x φ) := by
  by_cases hxy : x = y
  · rw [← hψ_eq hxy] at h; exact NDP.exI_same h
  · exact exI_via_eq_P heq (hψ_ne hxy) h

def allCongr_free_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {x : ℕ} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.all x φ) (.all x ψ)) := by
  refine NDP.iffI (.impI (NDP.allI_free (fun χ hχ ↦ ?_) ?_)) (.impI (NDP.allI_free (fun χ hχ ↦
    ?_) ?_))
  · cases hχ with
    | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
    | tail _ ht => exact hΓ χ ht
  · exact .impE (NDP.iffEL (NDP.weaken1 h)) (NDP.allE_same_any NDP.hyp0)
  · cases hχ with
    | head => simp only [FOFormulaP.hasFree, natEq_self, Bool.not_true, Bool.false_and]
    | tail _ ht => exact hΓ χ ht
  · exact .impE (NDP.iffER (NDP.weaken1 h)) (NDP.allE_same_any NDP.hyp0)

def exCongr_free_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {x : ℕ} {φ ψ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree x = false) (h : NDP Ax Γ (.iff φ ψ)) :
    NDP Ax Γ (.iff (.ex x φ) (.ex x ψ)) :=
  NDP.notCongr (allCongr_free_P hΓ (NDP.notCongr h))

def liftCGB2 {Γ : List FOFormulaP} {ψ₀ : FOFormula} (d : ND CGB2Ax [] ψ₀) :
    NDP AxPRaw Γ (toFormulaP ψ₀) :=
  NDP.weakenNil (NDP.ax (Or.inl ⟨ψ₀, rfl, d⟩))

def eqCongrIff_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP Ax Γ (.eq a₁ a₂)) (hb : NDP Ax Γ (.eq b₁ b₂)) :
    NDP Ax Γ (.iff (.eq a₁ b₁) (.eq a₂ b₂)) :=
  NDP.iffI
    (.impI (NDP.eqTrans' (NDP.eqSymm (NDP.weaken1 ha)) (NDP.eqTrans' NDP.hyp0 (NDP.weaken1 hb))))
    (.impI (NDP.eqTrans' (NDP.weaken1 ha) (NDP.eqTrans' NDP.hyp0 (NDP.eqSymm (NDP.weaken1 hb)))))

def memCongrIff_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP Ax Γ (.eq a₁ a₂)) (hb : NDP Ax Γ (.eq b₁ b₂)) :
    NDP Ax Γ (.iff (.mem a₁ b₁) (.mem a₂ b₂)) :=
  NDP.iffI
    (.impI (NDP.eqMemRE (NDP.weaken1 hb) (NDP.eqMemLE (NDP.weaken1 ha) NDP.hyp0)))
    (.impI (NDP.eqMemRE (NDP.eqSymm (NDP.weaken1 hb)) (NDP.eqMemLE (NDP.eqSymm (NDP.weaken1 ha))
      NDP.hyp0)))

private def foSubM_congrP {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foSubM a₁ b₁)) (toFormulaP (foSubM a₂ b₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) ha) hb

def foSingM_congrP {Γ : List FOFormulaP} {w₁ w₂ x₁ x₂ : ℕ}
    (hw : NDP AxPRaw Γ (.eq w₁ w₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foSingM w₁ x₁)) (toFormulaP (foSingM w₂ x₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSingM_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hw) hx

private def foPairM_congrP {Γ : List FOFormulaP} {p₁ p₂ x₁ x₂ y₁ y₂ : ℕ}
    (hp : NDP AxPRaw Γ (.eq p₁ p₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ
      (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foPairM p₁ x₁ y₁)) (toFormulaP (foPairM p₂ x₂ y₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foPairM_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hp) hx) hy

private def foKPairM_congrP {Γ : List FOFormulaP} {p₁ p₂ x₁ x₂ y₁ y₂ : ℕ}
    (hp : NDP AxPRaw Γ (.eq p₁ p₂)) (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ
      (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foKPairM p₁ x₁ y₁)) (toFormulaP (foKPairM p₂ x₂ y₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foKPairM_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hp) hx) hy

def foMemS_congrP {Γ : List FOFormulaP} {x₁ x₂ y₁ y₂ : ℕ}
    (hx : NDP AxPRaw Γ (.eq x₁ x₂)) (hy : NDP AxPRaw Γ (.eq y₁ y₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foMemS x₁ y₁)) (toFormulaP (foMemS x₂ y₂))) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foMemS_congr (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hx) hy

private def foPairIn_congrP {Γ : List FOFormulaP} {r₁ r₂ a₁ a₂ b₁ b₂ : ℕ}
    (hr : NDP AxPRaw Γ (.eq r₁ r₂)) (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ
      (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (toFormulaP (foPairIn r₁ a₁ b₁)) (toFormulaP (foPairIn r₂ a₂ b₂))) :=
  .impE (.impE (.impE (liftCGB2 (ND.impI (ND.impI (ND.impI
    (foPairIn_congr (Ax := CGB2Ax) ND.hyp2 ND.hyp1 ND.hyp0))))) hr) ha) hb

def hullB_elim_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d : ℕ}
    (hB : NDP Ax Γ (foHullBP φ c d)) (hex : NDP Ax Γ (.ex d φ)) :
    NDP Ax Γ (.ex d (.and φ (.mem d c))) := by
  have h1 : NDP Ax [foHullBP φ c d, .ex d φ] (.ex d (.and φ (.mem d c))) := by
    refine NDP.notI (NDP.notE NDP.hyp2 ?_)
    have hall_imp : NDP Ax [.all d (.not (.and φ (.mem d c))), foHullBP φ c d, .ex d φ]
        (.all d (.imp φ (.not (.mem d c)))) := by
      refine NDP.allI_free (fun χ hχ ↦ ?_) (.impI (NDP.notI ?_))
      · cases hχ with
        | head => simp [FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht with
          | head => simp [foHullBP, FOFormulaP.hasFree, natEq_self]
          | tail _ ht2 => cases ht2 with
            | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
            | tail _ ht3 => cases ht3
      · exact NDP.notE (NDP.allE_same_any NDP.hyp2) (NDP.andI NDP.hyp1 NDP.hyp0)
    refine NDP.allI_free (fun χ hχ ↦ ?_) (NDP.notI ?_)
    · cases hχ with
      | head => simp [FOFormulaP.hasFree, natEq_self]
      | tail _ ht => cases ht with
        | head => simp [foHullBP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht2 => cases ht2 with
          | head => simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
          | tail _ ht3 => cases ht3
    · exact NDP.notE (.impE (NDP.allE_same_any NDP.hyp2) NDP.hyp0) (NDP.weaken1 hall_imp)
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hex) hB

private def hullP_upper_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hP : NDP Ax Γ (foHullPP φ c d h)) (hm : NDP Ax Γ (.mem d c)) :
    NDP Ax Γ (.ex h φ) := by
  have h1 : NDP Ax [foHullPP φ c d h, .mem d c] (.ex h φ) := by
    refine NDP.notI (NDP.notE (.impE (NDP.allE_same_any NDP.hyp1) ?_) NDP.hyp2)
    have h2 : NDP Ax [.all h (.not φ)] (.all h (.imp (foHullSP φ c d h) (.not φ))) :=
      NDP.allI_free
        (fun χ hχ ↦ by
          cases hχ with
          | head => simp [FOFormulaP.hasFree, natEq_self]
          | tail _ ht => cases ht)
        (.impI (NDP.allE_same_any NDP.hyp1))
    exact .impE (NDP.weakenNil (.impI h2)) NDP.hyp0
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hm) hP

private def hullP_hullS_P {Ax : FOFormulaP →
    Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hP : NDP Ax Γ (foHullPP φ c d h)) (hm : NDP Ax Γ (.mem d c)) :
    NDP Ax Γ (foHullSP φ c d h) := by
  have h1 : NDP Ax [foHullPP φ c d h, .mem d c] (foHullSP φ c d h) := by
    refine NDP.byContra (NDP.notE (.impE (NDP.allE_same_any NDP.hyp1) ?_) NDP.hyp2)
    have h2 : NDP Ax [.not (foHullSP φ c d h)] (.all h (.imp (foHullSP φ c d h) (.not φ))) :=
      NDP.allI_free (fun χ hχ ↦ by cases hχ with
        | head => simp [foHullSP, FOFormulaP.hasFree, FOFormulaP.not, natEq_self]
        | tail _ ht => cases ht)
        (.impI (NDP.absurd NDP.hyp0 NDP.hyp1))
    exact .impE (NDP.weakenNil (.impI h2)) NDP.hyp0
  exact .impE (.impE (NDP.weakenNil (.impI (.impI h1))) hm) hP

private def foSub_iff_foSubM_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {c d h : ℕ}
    (hcd : c ≠ d) (hch : c ≠ h) :
    NDP Ax Γ (.iff (foSubP c d h) (toFormulaP (foSubM h d))) := by
  let w := max h d + 1
  by_cases hcw : c = w
  · subst hcw; exact NDP.iffRefl _
  · have hren := NDP.alphaRename_nil (Ax := Ax) (x := c) (y := w)
      (φ := .imp (.mem c h) (.mem c d)) rfl (by
        simp [FOFormulaP.usesVar, FOFormulaP.natEq_false_of_ne' (Ne.symm hcw),
          FOFormulaP.natEq_false_of_ne' (show w ≠ h by omega),
          FOFormulaP.natEq_false_of_ne' (show w ≠ d by omega)])
    have hsub : (FOFormulaP.imp (.mem c h) (.mem c d)).subst c w = .imp (.mem w h) (.mem w d) := by
      simp [FOFormulaP.subst, ite_eq_right (Ne.symm hch), ite_eq_right (Ne.symm hcd)]
    rw [hsub] at hren
    exact NDP.weakenNil hren

private def hullS_elim_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {φ : FOFormulaP} {c d h : ℕ}
    (hcd : c ≠ d) (hch : c ≠ h)
    (hS : NDP Ax Γ (foHullSP φ c d h)) (hsub : NDP Ax Γ (toFormulaP (foSubM h d))) :
    NDP Ax Γ (foHullBP φ c d) :=
  .impE (NDP.allE_same_any hS) (.impE (NDP.iffER (foSub_iff_foSubM_P hcd hch)) hsub)

def hull_seed_P {Γ : List FOFormulaP} (Φ Φa : FOFormulaP) (c d h a : ℕ)
    (hp0 : Φ.onlyPred0 = true) (hok : Φ.predLenOK = true) (hΦc : Φ.usesVar c = false)
    (hcongr : NDP AxPRaw [] (.imp (.eq h a) (.iff Φ Φa)))
    (hΦa : Φa.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hca : c ≠ a) (hdh : d ≠ h) (hda : d ≠ a) :
    NDP AxPRaw Γ (.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))) := by
  have hraw : NDP AxPRaw [] (.all h (.ex c (.and (foHullPP Φ c d h) (foHullBP Φ c d)))) :=
    NDP.allI rfl (NDP.ax (Or.inr ⟨Φ, c, d, h, hp0, hok, hΦc, hcd, hch, rfl⟩))
  have heq : NDP AxPRaw [] (.imp (.eq h a)
      (.iff (.ex c (.and (foHullPP Φ c d h) (foHullBP Φ c d)))
            (.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))))) := by
    refine .impI (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hch,
          FOFormulaP.natEq_false_of_ne' hca]
      | tail _ ht => cases ht) ?_)
    refine Hull.andCongrG (NDP.iffRefl _) ?_
    refine allCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
          FOFormulaP.natEq_false_of_ne' hda]
      | tail _ ht => cases ht) ?_
    have hφiff : NDP AxPRaw [.eq h a] (.iff Φ Φa) := .impE (NDP.weakenNil hcongr) NDP.hyp0
    refine NDP.impCongr hφiff (NDP.notCongr (allCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
          FOFormulaP.natEq_false_of_ne' hda]
      | tail _ ht => cases ht) (NDP.impCongr hφiff (NDP.iffRefl _))))
  have hfree : (FOFormulaP.ex c (.and (foHullPP Φ c d h) (foHullBP Φa c d))).hasFree h = false := by
    simp [foHullPP, foHullBP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.natEq_false_of_ne' (Ne.symm hch), hΦa]
  exact NDP.weakenNil (allE_via_eq_P heq hfree hraw)

@[no_expose] def hullP_upper'_P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} (Φ Φu : FOFormulaP)
    {c d h u : ℕ}
    (hcongr : NDP Ax [] (.imp (.eq d u) (.iff Φ Φu)))
    (hΦu_d : Φu.hasFree d = false)
    (hdc : d ≠ c) (hdh : d ≠ h) (hdu : d ≠ u) (hhu : h ≠ u)
    (hP : NDP Ax Γ (foHullPP Φ c d h)) (hm : NDP Ax Γ (.mem u c)) :
    NDP Ax Γ (.ex h Φu) := by
  have hall : NDP Ax [foHullPP Φ c d h] (.all d (.imp (.mem d c) (.ex h Φ))) :=
    NDP.allI_free
      (fun χ hχ ↦ by
        cases hχ with
        | head => simp [foHullPP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht)
      (.impI (hullP_upper_P NDP.hyp1 NDP.hyp0))
  have h1 : NDP Ax Γ (.all d (.imp (.mem d c) (.ex h Φ))) :=
    .impE (NDP.weakenNil (.impI hall)) hP
  have himp : NDP Ax Γ (.imp (.mem u c) (.ex h Φu)) :=
    allE_via_eq_P (x := d) (y := u)
      (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl c))
        (exCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' hhu]
          | tail _ ht => cases ht) (.impE (NDP.weakenNil hcongr) NDP.hyp0))))
      (by simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
            FOFormulaP.natEq_false_of_ne' hdu, FOFormulaP.natEq_false_of_ne' hdc, hΦu_d])
      h1
  exact .impE himp hm

@[no_expose] def hullP_hullB'_P {Γ : List FOFormulaP} (Φ Φp : FOFormulaP) {c d h u p : ℕ}
    (hcongr : NDP AxPRaw [] (.imp (.eq h p) (.iff Φ Φp)))
    (hΦp_h : Φp.hasFree h = false)
    (hcd : c ≠ d) (hch : c ≠ h) (hdu : d ≠ u) (hdp : d ≠ p) (hdh : d ≠ h) (hhu : h ≠ u) (hhp : h ≠
      p)
    (hP : NDP AxPRaw Γ (foHullPP Φ c d h)) (hm : NDP AxPRaw Γ (.mem u c))
    (hsub : NDP AxPRaw Γ (toFormulaP (foSubM p u))) :
    NDP AxPRaw Γ (foHullBP Φp c d) := by
  have hall1 : NDP AxPRaw [foHullPP Φ c d h]
      (.all d (.imp (.mem d c) (.all h (.imp (toFormulaP (foSubM h d)) (foHullBP Φ c d))))) := by
    refine NDP.allI_free
      (fun χ hχ ↦ by
        cases hχ with
        | head => simp [foHullPP, FOFormulaP.hasFree, natEq_self]
        | tail _ ht => cases ht)
      (.impI (NDP.allI_free (fun χ hχ ↦ ?_) (.impI ?_)))
    · cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
          FOFormulaP.natEq_false_of_ne' (Ne.symm hch)]
      | tail _ ht => cases ht with
        | head => simp [foHullPP, FOFormulaP.hasFree, FOFormulaP.not, natEq_self,
            FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' (Ne.symm hch)]
        | tail _ ht2 => cases ht2
    · exact hullS_elim_P hcd hch (hullP_hullS_P NDP.hyp2 NDP.hyp1) NDP.hyp0
  have hall2 : NDP AxPRaw Γ (.all h (.imp (toFormulaP (foSubM h u)) (foHullBP Φ c d))) := by
    have hstep := allE_via_eq_P (x := d) (y := u)
      (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl c))
        (allCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' (Ne.symm hdh),
              FOFormulaP.natEq_false_of_ne' hhu]
          | tail _ ht =>
            cases ht) (NDP.impCongr (foSubM_congrP (.eqRefl h) NDP.hyp0) (NDP.iffRefl _)))))
      (by simp [FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foSubM, foHullBP,
            FOFormulaP.not, natEq_self, FOFormulaP.natEq_false_of_ne' hdu,
              FOFormulaP.natEq_false_of_ne' (Ne.symm hcd)])
      (.impE (NDP.weakenNil (.impI hall1)) hP)
    exact .impE hstep hm
  have himp : NDP AxPRaw Γ (.imp (toFormulaP (foSubM p u)) (foHullBP Φp c d)) :=
    allE_via_eq_P (x := h) (y := p)
      (.impI (NDP.impCongr (foSubM_congrP NDP.hyp0 (.eqRefl u))
        (allCongr_free_P (fun χ hχ ↦ by cases hχ with
          | head =>
            simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
              FOFormulaP.natEq_false_of_ne' hdp]
          | tail _ ht => cases ht) (by
            have hφiff : NDP AxPRaw [.eq h p] (.iff Φ Φp) := .impE (NDP.weakenNil hcongr) NDP.hyp0
            exact NDP.impCongr hφiff (NDP.notCongr (allCongr_free_P (fun χ hχ ↦ by cases hχ with
              | head =>
                simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' hdh,
                  FOFormulaP.natEq_false_of_ne' hdp]
              | tail _ ht => cases ht) (NDP.impCongr hφiff (NDP.iffRefl _))))))))
      (by simp [FOFormulaP.hasFree, toFormulaP_hasFree, hasFree_foSubM, foHullBP,
            FOFormulaP.not, FOFormulaP.natEq_false_of_ne' hhp, FOFormulaP.natEq_false_of_ne' hhu,
            FOFormulaP.natEq_false_of_ne' (Ne.symm hch), hΦp_h])
      hall2
  exact .impE himp hsub

end HullPHelpers

end RepP

end OpenTuring.Theory.ZF.ORear.Internal
