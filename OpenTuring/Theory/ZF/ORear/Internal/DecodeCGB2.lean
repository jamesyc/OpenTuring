/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Relativization
import OpenTuring.Calculus.CGB2.Fold

/-! Decode and relativize internal CGB2 formulas. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

section DecodeAndRel

variable {M : Type} [PAStructure M] [PAModel M]

private noncomputable def decoderFold : OpenTuring.Calculus.CGB2.Fold M where
  name x _ := x
  atom c := if c = 1 then fBotA M else if c = 2 then fBotA M else fImpA (fBotA M) (fBotA M)
  imp := fImpA
  all := fAllA
  mem a b := fNegA (fMemA b a)
  neq a b := fNegA (fEqA a b)
  name_fun hx _ := hx
  atom_fun hc :=
    paFun_ite (paDef_eq hc (paFun_const 1)) (paFun_const (fBotA M))
      (paFun_ite (paDef_eq hc (paFun_const 2)) (paFun_const (fBotA M))
        (paFun_const (fImpA (fBotA M) (fBotA M))))
  imp_fun := paFun_fImpA
  all_fun := paFun_fAllA
  mem_fun ha hb := paFun_fNegA (paFun_fMemA hb ha)
  neq_fun ha hb := paFun_fNegA (paFun_fEqA ha hb)

/-- Internal decoder mirroring `CGB2ToZFDecode.cgbDec` (`C_NEQ + G_B2`). -/
@[no_expose] noncomputable def cgbDecA (c : PAM M) : PAM M :=
  decoderFold.formula c

theorem paFun_cgbDecA {k : ℕ} {fc : (Fin k → PAM M) → PAM M} (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cgbDecA (fc xs)) :=
  decoderFold.formula_defined hc

theorem cgbDecA_lt4 {c : PAM M} (hc : c < 4) :
    cgbDecA c =
      if c = 1 then fBotA M else if c = 2 then fBotA M else fImpA (fBotA M) (fBotA M) :=
  decoderFold.formula_atom hc

theorem cgbDecA_zero : cgbDecA (0 : PAM M) = fImpA (fBotA M) (fBotA M) := by
  have h4pos : (0 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 0 < 4)
  have h02 : (0 : PAM M) ≠ 2 := by simpa using pam_nat_ne (M := M) (by decide : (0 : ℕ) ≠ 2)
  rw [cgbDecA_lt4 h4pos, ite_eq_right (Ne.symm one_ne_zero_pam), ite_eq_right h02]

theorem cgbDecA_one : cgbDecA (1 : PAM M) = fBotA M := by
  have h1lt4 : (1 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 1 < 4)
  rw [cgbDecA_lt4 h1lt4, ite_eq_left rfl]

theorem cgbDecA_cI {a b : PAM M} (_h0 : cIA (PAM M) a b ≠ 0) :
    cgbDecA (cIA (PAM M) a b) = fImpA (cgbDecA a) (cgbDecA b) :=
  decoderFold.formula_cIA a b

theorem cgbDecA_cQ (x a : PAM M) :
    cgbDecA (cQA (PAM M) x a) = fAllA x (cgbDecA a) :=
  decoderFold.formula_cQA x a

theorem cgbDecA_cM (a b : PAM M) :
    cgbDecA (cMA (PAM M) a b) = fNegA (fMemA b a) :=
  decoderFold.formula_cMA a b

theorem cgbDecA_cE (a b : PAM M) :
    cgbDecA (cEA (PAM M) a b) = fNegA (fEqA a b) :=
  decoderFold.formula_cEA a b

theorem cgbDecA_cF : cgbDecA (cFA (PAM M)) = fBotA M := by
  have h2lt4 : (2 : PAM M) < 4 := by simpa using pam_nat_lt (M := M) (by decide : 2 < 4)
  have h21 : (2 : PAM M) ≠ 1 := by simpa using pam_nat_ne (M := M) (by decide : (2 : ℕ) ≠ 1)
  rw [cFA_pam_eq, cgbDecA_lt4 h2lt4, ite_eq_right h21, ite_eq_left rfl]

theorem freshVarA_cgbDecA_le (c : PAM M) : freshVarA (cgbDecA c) ≤ c := by
  have hdef : PADef1 (fun c₀ : PAM M ↦ freshVarA (cgbDecA c₀) ≤ c₀) :=
    paDef_le (paFun_freshVarA (paFun_cgbDecA (paFun_proj 0))) (paFun_proj 0)
  refine strong_ind1 hdef (fun c₀ ih ↦ ?_) c
  by_cases hc0 : c₀ < 4
  · rw [cgbDecA_lt4 hc0]
    split_ifs <;> simp [fBotA, zero_le_pam]
  · have hcpos : 4 ≤ c₀ := le_of_not_gt hc0
    have hlt1 := fstC_sub4_lt hcpos
    have hlt2 := sndC_sub4_lt hcpos
    have i1 := le_trans (ih _ hlt1) (le_of_lt hlt1)
    have i2 := le_trans (ih _ hlt2) (le_of_lt hlt2)
    have hp1 : fstC (PAM M) ((c₀ - 4) / 4) + 1 ≤ c₀ := add_one_le_of_lt hlt1
    have hp2 : sndC (PAM M) ((c₀ - 4) / 4) + 1 ≤ c₀ := add_one_le_of_lt hlt2
    rcases code_casesA hcpos with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
    · nth_rw 1 [he]
      rw [cgbDecA_cI (cIA_ne_zero _ _), freshVarA_imp, max_le_iff]
      exact ⟨i1, i2⟩
    · nth_rw 1 [he]
      rw [cgbDecA_cQ, freshVarA_all, max_le_iff]
      exact ⟨hp2, i1⟩
    · nth_rw 1 [he]
      rw [cgbDecA_cM]
      simp [fNegA, fBotA, freshVarA_imp, freshVarA_mem, hp1, hp2, zero_le_pam]
    · nth_rw 1 [he]
      rw [cgbDecA_cE]
      simp [fNegA, fBotA, freshVarA_imp, freshVarA_eq, hp1, hp2, zero_le_pam]

/-! ### `fWFA`-Relativizer `relKA` and `cgbRelA` -/

def relKStep (L : PAM M → PAM M → PAM M → Prop) (φ K res : PAM M) : Prop :=
  ((fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) ∧ res = φ) ∨
  (fTagA φ = 4 ∧ ∃ r₁ r₂ : PAM M,
    L (fArg1A φ) K r₁ ∧ L (fArg2A φ) K r₂ ∧ res = fImpA r₁ r₂) ∨
  (fTagA φ = 5 ∧ ∃ r₁ : PAM M,
    L (fArg2A φ) K r₁ ∧ res = fAllA (fArg1A φ) (fImpA (fWFA K (fArg1A φ)) r₁))

/-- Same atomic and implication rules as membership relativization. Here the
guard is a formula with its own hierarchy binders, not an atom `x ∈ K`. -/
noncomputable def relKAlgebra (M : Type) [PAStructure M] [PAModel M] : FormulaAlgebra M :=
  { relativizeWFAlgebra M with
    quantify c K r := fAllA (fArg1A c) (fImpA (fWFA K (fArg1A c)) r)
    quantify_fun hc hK hr :=
      paFun_fAllA (paFun_fArg1A hc) (paFun_fImpA (paFun_fWFA hK (paFun_fArg1A hc)) hr) }

noncomputable def relKSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M :=
  (relKAlgebra M).toSpecAs relKStep (by
    funext L c K r
    apply propext
    simp only [relKStep, FormulaAlgebra.step, formulaStep, relKAlgebra, relativizeWFAlgebra,
      or_and_right, or_assoc])

theorem relKStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {φ K res : PAM M}
    (hm : ∀ φ' K' res', φ' < φ → L₁ φ' K' res' → L₂ φ' K' res')
    (h : relKStep L₁ φ K res) : relKStep L₂ φ K res :=
  (relKSpec M).mono hm h

/-- Relativize all universal quantifiers in `φ` to `fWFA K` (matching `CGB2ToZFDecode.relK`). -/
noncomputable def relKA (K φ : PAM M) : PAM M :=
  (relKSpec M).eval φ K

/-- The relativized decoding of a `C_NEQ + G_B2` code (matching `CGB2ToZFDecode.cgbRel`). -/
noncomputable def cgbRelA (K c : PAM M) : PAM M :=
  relKA K (cgbDecA c)

theorem paFun_relKA {k : ℕ} {fK fφ : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ relKA (fK xs) (fφ xs)) :=
  (relKSpec M).paFun_app hφ hK

theorem paFun_cgbRelA {k : ℕ} {fK fc : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hc : PAFunN k fc) :
    PAFunN k (fun xs ↦ cgbRelA (fK xs) (fc xs)) :=
  paFun_relKA hK (paFun_cgbDecA hc)

@[simp] theorem relKA_of_fTag_le_three {K φ : PAM M}
    (ht : fTagA φ = 0 ∨ fTagA φ = 1 ∨ fTagA φ = 2 ∨ fTagA φ = 3) :
    relKA K φ = φ := by
  have h := (relKSpec M).spec φ K
  unfold relKA
  rcases h with ⟨_, hr⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · exact hr
  · exact False.elim (tag03_disj' ht 4 (by simpa only [Nat.cast_ofNat] using h4))
  · exact False.elim (tag03_disj' ht 5 (by simpa only [Nat.cast_ofNat] using h5))

@[simp] theorem relKA_bot (K : PAM M) : relKA K (fBotA M) = fBotA M :=
  relKA_of_fTag_le_three (Or.inl fTagA_zero)

@[simp] theorem relKA_eq (K x y : PAM M) : relKA K (fEqA x y) = fEqA x y :=
  relKA_of_fTag_le_three (Or.inr (Or.inl (fTagA_eq x y)))

@[simp] theorem relKA_mem (K x y : PAM M) : relKA K (fMemA x y) = fMemA x y :=
  relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inl (fTagA_mem x y))))

@[simp] theorem relKA_imp (K φ ψ : PAM M) :
    relKA K (fImpA φ ψ) = fImpA (relKA K φ) (relKA K ψ) := by
  simpa only [relKA, relKSpec, FormulaAlgebra.toSpecAs_eq, relKAlgebra, relativizeWFAlgebra]
    using! (relKAlgebra M).eval_imp K φ ψ

@[simp] theorem relKA_neg (K φ : PAM M) : relKA K (fNegA φ) = fNegA (relKA K φ) := by
  simp [fNegA]

@[simp] theorem relKA_all (K x φ : PAM M) :
    relKA K (fAllA x φ) = fAllA x (fImpA (fWFA K x) (relKA K φ)) := by
  simpa only [relKA, relKSpec, FormulaAlgebra.toSpecAs_eq, relKAlgebra, relativizeWFAlgebra, fArg1A_all]
    using! (relKAlgebra M).eval_all K x φ

theorem relKA_hasBound {K x : PAM M} (hx : x < K) (φ : PAM M) :
    hasBoundA x (relKA K φ) = hasBoundA x φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ x₀ : PAM M, x₀ < K₀ →
      hasBoundA x₀ (relKA K₀ φ₀) = hasBoundA x₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 2 < xs 1 → hasBoundA (xs 2) (relKA (xs 1) (xs 0)) = hasBoundA (xs 2) (xs 0)) :=
      paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 1))
        (paDef_eq
          (paFun_hasBoundA (paFun_proj 2) (paFun_relKA (paFun_proj 1) (paFun_proj 0)))
          (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun x₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ x₀ hx₀ ↦ ?_) φ K x hx
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relKA_eq]
  · rw [h, relKA_mem]
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relKA_imp, hasBoundA_imp]
    conv_rhs => rw [h, hasBoundA_imp]
    rw [ih _ hlt₁ K₀ x₀ hx₀, ih _ hlt₂ K₀ x₀ hx₀]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    conv_lhs => rw [h, relKA_all, hasBoundA_all, hasBoundA_imp, fWFA_hasBound hx₀]
    conv_rhs => rw [h, hasBoundA_all]
    rw [ih _ hlt₂ K₀ x₀ hx₀]
    rcases hasBoundA_bit x₀ (fArg2A c) with hb | hb <;>
      simp [hb, bOrA, one_ne_zero_pam]

theorem relKA_hasFree {K v : PAM M} (hv : v < K) (φ : PAM M) (hφ : freshVarA φ ≤ K) :
    hasFreeA v (relKA K φ) = hasFreeA v φ := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ K₀ v₀ : PAM M, v₀ < K₀ → freshVarA φ₀ ≤ K₀ →
      hasFreeA v₀ (relKA K₀ φ₀) = hasFreeA v₀ φ₀) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        xs 2 < xs 1 → freshVarA (xs 0) ≤ xs 1 →
        hasFreeA (xs 2) (relKA (xs 1) (xs 0)) = hasFreeA (xs 2) (xs 0)) :=
      paDef_imp (paDef_lt (paFun_proj 2) (paFun_proj 1))
        (paDef_imp (paDef_le (paFun_freshVarA (paFun_proj 0)) (paFun_proj 1))
          (paDef_eq
            (paFun_hasFreeA (paFun_proj 2) (paFun_relKA (paFun_proj 1) (paFun_proj 0)))
            (paFun_hasFreeA (paFun_proj 2) (paFun_proj 0))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun c ih K₀ v₀ hv₀ hle ↦ ?_) φ K v hv hφ
  rcases fCasesA c with hz | h | h | h | h | h
  · rw [relKA_of_fTag_le_three (Or.inl hz)]
  · rw [h, relKA_eq]
  · rw [h, relKA_mem]
  · rw [h, relKA_of_fTag_le_three (Or.inr (Or.inr (Or.inr (fTagA_pred _ _))))]
  · have hlt₁ : fArg1A c < c := by simpa [← h] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_imp, max_le_iff] at hle
    conv_lhs => rw [h, relKA_imp, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_imp]
    rw [ih _ hlt₁ K₀ v₀ hv₀ hle.1, ih _ hlt₂ K₀ v₀ hv₀ hle.2]
  · have hlt₂ : fArg2A c < c := by simpa [← h] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [h, freshVarA_all, max_le_iff] at hle
    conv_lhs => rw [h, relKA_all, hasFreeA_all, hasFreeA_imp]
    conv_rhs => rw [h, hasFreeA_all]
    rw [ih _ hlt₂ K₀ v₀ hv₀ hle.2]
    by_cases hvz : v₀ = fArg1A c
    · subst hvz; simp [bEqA, bNotA, bAndA]
    · rw [fWFA_hasFree hvz hv₀]
      rcases hasFreeA_bit v₀ (fArg2A c) with hf | hf <;>
        simp [bEqA, bNotA, bAndA, bOrA, hvz, hf, one_ne_zero_pam]

theorem cgbRelA_hasFree {K c v : PAM M} (hc : c ≤ K) (hv : v < K) :
    hasFreeA v (cgbRelA K c) = hasFreeA v (cgbDecA c) :=
  relKA_hasFree hv (cgbDecA c) (le_trans (freshVarA_cgbDecA_le c) hc)

theorem cgbRelA_cI_iff (K a b Γ : PAM M) :
    NDProvA (ZFAxA (M := M)) Γ
      (fIffA (cgbRelA K (cIA (PAM M) a b)) (fImpA (cgbRelA K a) (cgbRelA K b))) := by
  simp only [cgbRelA, cgbDecA_cI (cIA_ne_zero a b), relKA_imp]
  exact ndProvA_iffRefl _ Γ _

theorem cgbRelA_cI {K a b : PAM M} (h0 : cIA (PAM M) a b ≠ 0) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) := by
  simp only [cgbRelA, cgbDecA_cI h0, relKA_imp]

theorem cgbRelA_cI_eq (K a b : PAM M) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) :=
  cgbRelA_cI (cIA_ne_zero a b)

theorem cgbRelA_cI' {K a b : PAM M} (_h0 : ¬ (a = 0 ∧ b = 0)) :
    cgbRelA K (cIA (PAM M) a b) = fImpA (cgbRelA K a) (cgbRelA K b) :=
  cgbRelA_cI (cIA_ne_zero a b)

theorem cgbRelA_cQ (K x a : PAM M) :
    cgbRelA K (cQA (PAM M) x a) = fAllA x (fImpA (fWFA K x) (cgbRelA K a)) := by
  simp only [cgbRelA, cgbDecA_cQ, relKA_all]

theorem cgbRelA_cM (K a b : PAM M) :
    cgbRelA K (cMA (PAM M) a b) = fNegA (fMemA b a) := by
  simp only [cgbRelA, cgbDecA_cM, relKA_neg, relKA_mem]

theorem cgbRelA_cE (K a b : PAM M) :
    cgbRelA K (cEA (PAM M) a b) = fNegA (fEqA a b) := by
  simp only [cgbRelA, cgbDecA_cE, relKA_neg, relKA_eq]

theorem cgbRelA_cF (K : PAM M) :
    cgbRelA K (cFA (PAM M)) = fBotA M := by
  simp only [cgbRelA, cgbDecA_cF, relKA_bot]

theorem cgbRelA_one (K : PAM M) : cgbRelA K (1 : PAM M) = fBotA M := by
  simp only [cgbRelA, cgbDecA_one, relKA_bot]

/-! ### Variable Lists, `wfMapA`, `freeVarsUpToA`, and `ndDischargeListA` -/

def wfMapStep (L : PAM M → PAM M → PAM M → Prop) (S K res : PAM M) : Prop :=
  (S = 0 ∧ res = 0) ∨
  (S ≠ 0 ∧ ∃ r : PAM M, L (fListTailA S) K r ∧ res = fConsA (fWFA K (fListHeadA S)) r)

theorem wfMapStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {S K res : PAM M}
    (hm : ∀ S' K' res', S' < S → L₁ S' K' res' → L₂ S' K' res')
    (h : wfMapStep L₁ S K res) : wfMapStep L₂ S K res := by
  rcases h with h0 | ⟨hS, r, hl, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hS, r, hm _ _ _ (fListTailA_lt hS) hl, hr⟩

noncomputable def wfMapSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := wfMapStep
  mono := wfMapStep_mono
  det {L₁ L₂ S K r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨h01, hr1⟩ | ⟨hS1, a₁, hl1, hr1⟩ <;>
    rcases hs2 with ⟨h02, hr2⟩ | ⟨hS2, a₂, hl2, hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd h01 hS2
    · exact absurd h02 hS1
    · have ha : a₁ = a₂ := hdet _ _ _ _ (fListTailA_lt hS1) hl1 hl2
      rw [hr1, hr2, ha]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfk : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hd0 := paDef_and (paDef_eq hfc (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_not (paDef_eq hfc (paFun_const 0)))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc)
          (paFun_fListTailA (paFun_weaken hfc)) (paFun_weaken hfk) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_fConsA (paFun_fWFA (paFun_weaken hfk) (paFun_fListHeadA (paFun_weaken hfc)))
            (paFun_proj (Fin.last 3))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [wfMapStep, fe]
      simp only [Fin.snoc_last, Fin.init_snoc])
      (paDef_or hd0 hd1)
  step_ex S K ih := by
    by_cases hS : S = 0
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := wfMapStep) wfMapStep_mono S K 0 (Or.inl ⟨hS, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fListTailA S) (fListTailA_lt hS) K
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := wfMapStep) wfMapStep_mono ht1 hl1 S K
          (fConsA (fWFA K (fListHeadA S)) r1) (fListTailA_lt hS)
          (fun _ l1 ↦ Or.inr ⟨hS, r1, l1, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩

/-- Map `v ↦ fWFA K v` over an encoded variable list `S`. -/
noncomputable def wfMapA (K S : PAM M) : PAM M :=
  (wfMapSpec M).eval S K

theorem paFun_wfMapA {k : ℕ} {fK fS : (Fin k → PAM M) → PAM M}
    (hK : PAFunN k fK) (hS : PAFunN k fS) :
    PAFunN k (fun xs ↦ wfMapA (fK xs) (fS xs)) :=
  (wfMapSpec M).paFun_app hS hK

@[simp] theorem wfMapA_zero (K : PAM M) : wfMapA K 0 = 0 := by
  have h := (wfMapSpec M).spec (0 : PAM M) K
  unfold wfMapA
  rcases h with ⟨_, hr⟩ | ⟨h0, _⟩
  · exact hr
  · exact absurd rfl h0

theorem wfMapA_cons (K v S : PAM M) :
    wfMapA K (fConsA v S) = fConsA (fWFA K v) (wfMapA K S) := by
  have h := (wfMapSpec M).spec (fConsA v S) K
  unfold wfMapA at h ⊢
  rcases h with ⟨h0, _⟩ | ⟨_, r, ⟨_, hr⟩, hres⟩
  · exact absurd h0 (fConsA_ne_zero v S)
  · rw [fListTailA_cons] at hr
    rw [hres, fListHeadA_cons, ← hr]

theorem wfMapA_append (K L S : PAM M) :
    wfMapA K (fListAppendA L S) = fListAppendA (wfMapA K L) (wfMapA K S) := by
  have hdef : PADef1 (fun L₀ : PAM M ↦ ∀ K₀ S₀ : PAM M,
      wfMapA K₀ (fListAppendA L₀ S₀) = fListAppendA (wfMapA K₀ L₀) (wfMapA K₀ S₀)) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        wfMapA (xs 1) (fListAppendA (xs 0) (xs 2)) =
          fListAppendA (wfMapA (xs 1) (xs 0)) (wfMapA (xs 1) (xs 2))) :=
      paDef_eq
        (paFun_wfMapA (paFun_proj 1) (paFun_fListAppendA (paFun_proj 0) (paFun_proj 2)))
        (paFun_fListAppendA (paFun_wfMapA (paFun_proj 1) (paFun_proj 0))
          (paFun_wfMapA (paFun_proj 1) (paFun_proj 2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun S₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun L₀ ih K₀ S₀ ↦ ?_) L K S
  by_cases hL : L₀ = 0
  · subst hL; simp [fListAppendA_zero]
  · have hη := fConsA_eta hL
    conv_lhs => rw [hη, fListAppendA_cons, wfMapA_cons]
    conv_rhs => rw [hη, wfMapA_cons, fListAppendA_cons]
    rw [ih _ (fListTailA_lt hL) K₀ S₀]

theorem ctxMemA_wfMapA_iff (K ψ S : PAM M) :
    ctxMemA ψ (wfMapA K S) ↔ ∃ v : PAM M, fListHasA v S = 1 ∧ ψ = fWFA K v := by
  have hdef : PADef1 (fun S₀ : PAM M ↦ ∀ K₀ ψ₀ : PAM M,
      ctxMemA ψ₀ (wfMapA K₀ S₀) ↔ ∃ v : PAM M, fListHasA v S₀ = 1 ∧ ψ₀ = fWFA K₀ v) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        ctxMemA (xs 2) (wfMapA (xs 1) (xs 0)) ↔
          ∃ v : PAM M, fListHasA v (xs 0) = 1 ∧ xs 2 = fWFA (xs 1) v) :=
      paDef_iff
        (paDef_ctxMemA (paFun_proj 2) (paFun_wfMapA (paFun_proj 1) (paFun_proj 0)))
        (paDef_ex (paDef_and
          (paDef_eq (paFun_fListHasA (paFun_proj (Fin.last 3)) (paFun_proj 0)) (paFun_const 1))
          (paDef_eq (paFun_proj 2) (paFun_fWFA (paFun_proj 1) (paFun_proj (Fin.last 3))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun K₀ ↦ forall_congr' fun ψ₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun S₀ ih K₀ ψ₀ ↦ ?_) S K ψ
  by_cases hS : S₀ = 0
  · subst hS
    simp only [wfMapA_zero, ctxMemA_zero_iff, fListHasA_zero, false_iff, not_exists, not_and]
    intro _ h1 _
    exact one_ne_zero_pam h1.symm
  · have hη := fConsA_eta hS
    conv_lhs => rw [hη, wfMapA_cons, ctxMemA_cons_iff]
    rw [ih _ (fListTailA_lt hS) K₀ ψ₀]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · refine ⟨fListHeadA S₀, ?_, rfl⟩
        conv_lhs => rhs; rw [hη]
        exact fListHasA_head_eq_one (fListHeadA S₀) (fListTailA S₀)
      · exact ⟨v, by rw [hη]; exact fListHasA_tail_eq_one hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      conv at hv => rw [hη, fListHasA_cons]
      rw [bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not] at hv
      rcases hv with rfl | htail
      · exact Or.inl rfl
      · refine Or.inr ⟨v, ?_, rfl⟩
        rcases fListHasA_bit v (fListTailA S₀) with h0 | h1
        · exact absurd h0 htail
        · exact h1

theorem ctxMemA_wfMapA_of {K v S : PAM M} (h : fListHasA v S = 1) :
    ctxMemA (fWFA K v) (wfMapA K S) :=
  (ctxMemA_wfMapA_iff K (fWFA K v) S).mpr ⟨v, h, rfl⟩

theorem ctxFreshA_wfMapA {K x S : PAM M} (hx : x < K) (hxS : fListHasA x S = 0) :
    CtxFreshA x (wfMapA K S) := by
  intro ψ hψ
  rcases (ctxMemA_wfMapA_iff K ψ S).mp hψ with ⟨v, hv, rfl⟩
  have hxv : x ≠ v := by rintro rfl; rw [hv] at hxS; exact one_ne_zero_pam hxS
  exact fWFA_hasFree hxv hx

/-- Discharge superfluous `fWFA K` hypotheses on variables in `L` not free in `θ`. -/
theorem ndDischargeListA (kS : StagesKitA M) {K : PAM M} (S θ L : PAM M)
    (hK : ∀ v : PAM M, fListHasA v L = 1 → v < K)
    (hS : ∀ v : PAM M, fListHasA v L = 1 → hasFreeA v θ = 1 → fListHasA v S = 1)
    (hd : NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L S)) θ) :
    NDProvA (ZFAxA (M := M)) (wfMapA K S) θ := by
  have hdef : PADef1 (fun L₀ : PAM M ↦
      (∀ v : PAM M, fListHasA v L₀ = 1 → v < K) →
      (∀ v : PAM M, fListHasA v L₀ = 1 → hasFreeA v θ = 1 → fListHasA v S = 1) →
      NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA L₀ S)) θ →
      NDProvA (ZFAxA (M := M)) (wfMapA K S) θ) := by
    have p1b : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 1 → xs 1 < K) :=
      paDef_imp
        (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
        (paDef_lt (paFun_proj 1) (paFun_const K))
    have p1 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        ∀ v : PAM M, fListHasA v (xs 0) = 1 → v < K) := by
      refine paDefN_congr (fun xs ↦ forall_congr' fun v ↦ ?_) (paDef_all p1b)
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    have p2b : PADefN 2 (fun xs : Fin 2 → PAM M ↦
        fListHasA (xs 1) (xs 0) = 1 → hasFreeA (xs 1) θ = 1 → fListHasA (xs 1) S = 1) :=
      paDef_imp
        (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_proj 0)) (paFun_const 1))
        (paDef_imp
          (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_const θ)) (paFun_const 1))
          (paDef_eq (paFun_fListHasA (paFun_proj 1) (paFun_const S)) (paFun_const 1)))
    have p2 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        ∀ v : PAM M, fListHasA v (xs 0) = 1 → hasFreeA v θ = 1 → fListHasA v S = 1) := by
      refine paDefN_congr (fun xs ↦ forall_congr' fun v ↦ ?_) (paDef_all p2b)
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
        show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    have p3 : PADefN 1 (fun xs : Fin 1 → PAM M ↦
        NDProvA (ZFAxA (M := M)) (wfMapA K (fListAppendA (xs 0) S)) θ) :=
      paDef_ndProvA paDef_zfAxA
        (paFun_wfMapA (paFun_const K) (paFun_fListAppendA (paFun_proj (0 : Fin 1)) (paFun_const S)))
        (paFun_const θ)
    have p4 : PADefN 1 (fun _ : Fin 1 → PAM M ↦
        NDProvA (ZFAxA (M := M)) (wfMapA K S) θ) :=
      paDef_ndProvA paDef_zfAxA (k := 1)
        (paFun_wfMapA (paFun_const (k := 1) K) (paFun_const (k := 1) S)) (paFun_const (k := 1) θ)
    exact paDef_imp p1 (paDef_imp p2 (paDef_imp p3 p4))
  refine strong_ind1 hdef (fun L₀ ih hK₀ hS₀ hd₀ ↦ ?_) L hK hS hd
  by_cases hL : L₀ = 0
  · subst hL; simpa [fListAppendA_zero] using hd₀
  · have hη := fConsA_eta hL
    let l := fListHeadA L₀
    let L' := fListTailA L₀
    have hl_in : fListHasA l L₀ = 1 := by
      rw [hη]; exact fListHasA_head_eq_one _ _
    have hlK : l < K := hK₀ l hl_in
    have hK' : ∀ v : PAM M, fListHasA v L' = 1 → v < K := fun v hv ↦
      hK₀ v (by rw [hη]; exact fListHasA_tail_eq_one hv)
    have hS' : ∀ v : PAM M, fListHasA v L' = 1 → hasFreeA v θ = 1 → fListHasA v S = 1 :=
      fun v hv ↦ hS₀ v (by rw [hη]; exact fListHasA_tail_eq_one hv)
    have hd1 : NDProvA (ZFAxA (M := M)) (fConsA (fWFA K l) (wfMapA K (fListAppendA L' S))) θ := by
      have heq : wfMapA K (fListAppendA L₀ S) =
          fConsA (fWFA K l) (wfMapA K (fListAppendA L' S)) := by
        conv_lhs => rw [hη, fListAppendA_cons, wfMapA_cons]
      rwa [← heq]
    refine ih L' (fListTailA_lt hL) hK' hS' ?_
    rcases fListHasA_bit l (fListAppendA L' S) with h0 | h1
    · have hlS0 : fListHasA l S = 0 := by
        rcases fListHasA_bit l S with hs0 | hs1
        · exact hs0
        · exfalso
          have hmem : fListHasA l (fListAppendA L' S) = 1 :=
            (fListHasA_append_eq_one l L' S).mpr (Or.inr hs1)
          rw [hmem] at h0
          exact one_ne_zero_pam h0
      have hθl : hasFreeA l θ = 0 := by
        rcases hasFreeA_bit l θ with hf0 | hf1
        · exact hf0
        · have hs1 := hS₀ l hl_in hf1
          rw [hs1] at hlS0
          exact absurd hlS0 one_ne_zero_pam
      exact ndProvA_exE (ctxFreshA_wfMapA hlK h0) hθl (kS.nonempty _ K l hlK) hd1
    · exact ndProvA_weaken (fun ψ hψ ↦ by
        rw [ctxMemA_cons_iff] at hψ
        rcases hψ with rfl | hψ'
        · exact ctxMemA_wfMapA_of h1
        · exact hψ') hd1

/-- `freeVarsUpToA n φ`: encoded list of variables `v < n` with `hasFreeA v φ = 1`. -/
def freeVarsUpToStep (L : PAM M → PAM M → PAM M → Prop) (n φ res : PAM M) : Prop :=
  (n = 0 ∧ res = 0) ∨
  (0 < n ∧ ∃ r : PAM M, L (n - 1) φ r ∧
    res = if hasFreeA (n - 1) φ = 1 then fConsA (n - 1) r else r)

theorem freeVarsUpToStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop}
    {n φ res : PAM M}
    (hm : ∀ n' φ' res', n' < n → L₁ n' φ' res' → L₂ n' φ' res')
    (h : freeVarsUpToStep L₁ n φ res) : freeVarsUpToStep L₂ n φ res := by
  rcases h with h0 | ⟨hn, r, hl, hr⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hn, r, hm _ _ _ (sub_one_lt_of_pos hn) hl, hr⟩

noncomputable def freeVarsUpToSpec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := freeVarsUpToStep
  mono := freeVarsUpToStep_mono
  det {L₁ L₂ n φ r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨h01, hr1⟩ | ⟨hn1, a₁, hl1, hr1⟩ <;>
    rcases hs2 with ⟨h02, hr2⟩ | ⟨hn2, a₂, hl2, hr2⟩
    · exact hr1.trans hr2.symm
    · exact absurd h01 (ne_of_gt hn2)
    · exact absurd h02 (ne_of_gt hn1)
    · have ha : a₁ = a₂ := hdet _ _ _ _ (sub_one_lt_of_pos hn1) hl1 hl2
      rw [hr1, hr2, ha]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfn : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfφ : PAFunN 3 (fun xs ↦ entryArg (fe xs)) := paFun_entryArg hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hnm1 : PAFunN 3 (fun xs ↦ entryC (fe xs) - 1) := paFun_sub hfn (paFun_const 1)
    have hd0 := paDef_and (paDef_eq hfn (paFun_const 0)) (paDef_eq hfr (paFun_const 0))
    have hd1 := paDef_and (paDef_lt (paFun_const 0) hfn)
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfn)
          (paFun_weaken hnm1) (paFun_weaken hfφ) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (paFun_ite (paDef_eq (paFun_hasFreeA (paFun_weaken hnm1) (paFun_weaken hfφ))
            (paFun_const 1))
            (paFun_fConsA (paFun_weaken hnm1) (paFun_proj (Fin.last 3)))
            (paFun_proj (Fin.last 3))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [freeVarsUpToStep, fe]
      simp only [Fin.snoc_last, Fin.init_snoc])
      (paDef_or hd0 hd1)
  step_ex n φ ih := by
    by_cases hn : n = 0
    · obtain ⟨m, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := freeVarsUpToStep) freeVarsUpToStep_mono n φ 0 (Or.inl ⟨hn,
          rfl⟩)
      exact ⟨m, a, d, res, htr, hb⟩
    · have hpos : 0 < n := lt_of_le_of_ne (zero_le_pam n) (Ne.symm hn)
      obtain ⟨m1, a1, d1, r1, ht1, hl1⟩ := ih (n - 1) (sub_one_lt_of_pos hpos) φ
      let res := if hasFreeA (n - 1) φ = 1 then fConsA (n - 1) r1 else r1
      obtain ⟨m, a, d, r, htr, hb, _⟩ :=
        treeTrace_extend1 (Step := freeVarsUpToStep) freeVarsUpToStep_mono ht1 hl1 n φ
          res (sub_one_lt_of_pos hpos) (fun _ l1 ↦ Or.inr ⟨hpos, r1, l1, rfl⟩)
      exact ⟨m, a, d, r, htr, hb⟩

/-- List of all variables `v < n` with `hasFreeA v φ = 1`. -/
noncomputable def freeVarsUpToA (n φ : PAM M) : PAM M :=
  (freeVarsUpToSpec M).eval n φ

theorem paFun_freeVarsUpToA {k : ℕ} {fn fφ : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k fn) (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ freeVarsUpToA (fn xs) (fφ xs)) :=
  (freeVarsUpToSpec M).paFun_app hn hφ

@[simp] theorem freeVarsUpToA_zero (φ : PAM M) : freeVarsUpToA 0 φ = 0 := by
  have h := (freeVarsUpToSpec M).spec (0 : PAM M) φ
  unfold freeVarsUpToA
  rcases h with ⟨_, hr⟩ | ⟨hpos, _⟩
  · exact hr
  · exact absurd hpos (lt_irrefl 0)

theorem freeVarsUpToA_succ (n φ : PAM M) :
    freeVarsUpToA (n + 1) φ =
      if hasFreeA n φ = 1 then fConsA n (freeVarsUpToA n φ) else freeVarsUpToA n φ := by
  have h := (freeVarsUpToSpec M).spec (n + 1) φ
  unfold freeVarsUpToA at h ⊢
  rcases h with ⟨h0, _⟩ | ⟨_, r, ⟨_, hr⟩, hres⟩
  · exact absurd h0 (add_one_ne_zero n)
  · rw [add_sub_one_pam n] at hr hres
    rw [hres, hr]

theorem fListHasA_freeVarsUpToA_iff (v n φ : PAM M) :
    fListHasA v (freeVarsUpToA n φ) = 1 ↔ v < n ∧ hasFreeA v φ = 1 := by
  have hdef : PADef1 (fun n₀ : PAM M ↦ ∀ v₀ φ₀ : PAM M,
      fListHasA v₀ (freeVarsUpToA n₀ φ₀) = 1 ↔ v₀ < n₀ ∧ hasFreeA v₀ φ₀ = 1) := by
    have hbody : PADefN 3 (fun xs : Fin 3 → PAM M ↦
        fListHasA (xs 1) (freeVarsUpToA (xs 0) (xs 2)) = 1 ↔
          xs 1 < xs 0 ∧ hasFreeA (xs 1) (xs 2) = 1) :=
      paDef_iff
        (paDef_eq (paFun_fListHasA (paFun_proj 1)
          (paFun_freeVarsUpToA (paFun_proj 0) (paFun_proj 2))) (paFun_const 1))
        (paDef_and (paDef_lt (paFun_proj 1) (paFun_proj 0))
          (paDef_eq (paFun_hasFreeA (paFun_proj 1) (paFun_proj 2)) (paFun_const 1)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all (paDef_all hbody))
    refine forall_congr' fun v₀ ↦ forall_congr' fun φ₀ ↦ ?_
    rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef (fun n₀ ih v₀ φ₀ ↦ ?_) n v φ
  by_cases hn : n₀ = 0
  · subst hn; simp [not_lt_zero_pam, one_ne_zero_pam.symm]
  · obtain ⟨m, rfl⟩ := exists_add_one_of_ne_zero hn
    rw [freeVarsUpToA_succ]
    split_ifs with hfm
    · rw [fListHasA_cons, bOrA_eq_one_iff, ne_eq, bEqA_zero_iff, not_not]
      have ihm := ih m (lt_succ_self_pam m) v₀ φ₀
      constructor
      · rintro (rfl | hm)
        · exact ⟨lt_succ_self_pam _, hfm⟩
        · have hm1 : fListHasA v₀ (freeVarsUpToA m φ₀) = 1 := by
            rcases fListHasA_bit v₀ (freeVarsUpToA m φ₀) with h0 | h1
            · exact absurd h0 hm
            · exact h1
          rcases ihm.mp hm1 with ⟨hlt, hf⟩
          exact ⟨lt_trans hlt (lt_succ_self_pam m), hf⟩
      · rintro ⟨hlt, hf⟩
        rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hlt) with hltm | rfl
        · right
          have hm1 := ihm.mpr ⟨hltm, hf⟩
          rw [hm1]; exact one_ne_zero_pam
        · left; rfl
    · rw [ih m (lt_succ_self_pam m) v₀ φ₀]
      constructor
      · rintro ⟨hlt, hf⟩; exact ⟨lt_trans hlt (lt_succ_self_pam m), hf⟩
      · rintro ⟨hlt, hf⟩
        rcases le_iff_lt_or_eq.mp (lt_add_one_iff_le.mp hlt) with hltm | rfl
        · exact ⟨hltm, hf⟩
        · exact absurd hf hfm

theorem freeVarsUpToA_bot (n : PAM M) : freeVarsUpToA n (fBotA M) = 0 := by
  have hdef : PADef1 (fun n₀ : PAM M ↦ freeVarsUpToA n₀ (fBotA M) = 0) :=
    paDef_eq (paFun_freeVarsUpToA (paFun_proj 0) (paFun_const (fBotA M))) (paFun_const 0)
  refine strong_ind1 hdef (fun n₀ ih ↦ ?_) n
  by_cases hn : n₀ = 0
  · subst hn; simp
  · obtain ⟨m, rfl⟩ := exists_add_one_of_ne_zero hn
    rw [freeVarsUpToA_succ, hasFreeA_bot, ite_eq_right one_ne_zero_pam.symm]
    exact ih m (lt_succ_self_pam m)

theorem fListHasA_freeVarsUpToA_zero (v n φ : PAM M) (h : v < n → hasFreeA v φ = 0) :
    fListHasA v (freeVarsUpToA n φ) = 0 := by
  rcases fListHasA_bit v (freeVarsUpToA n φ) with h0 | h1
  · exact h0
  · rcases (fListHasA_freeVarsUpToA_iff v n φ).mp h1 with ⟨hlt, hf⟩
    rw [h hlt] at hf
    exact absurd hf.symm one_ne_zero_pam

end DecodeAndRel

end OpenTuring.Theory.ZF.ORear.Internal
