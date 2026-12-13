/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.PredicateSoundness

/-! Generalization, collection and separation for a parameter predicate. -/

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
section SGenCollSepP

local macro "hfp0" : tactic =>
  `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
    FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, foHullPP, foHullSP, foHullBP, foSubP,
    natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
    hasFree_foSingM, hasFree_foPairM, hasFree_foKPairM, hasFree_foSubM,
    hasFree_foMemS, hasFree_foPairIn, hasFree_foEmpty])

local syntax "hfpa" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| hfpa [$ts,*]) =>
    `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
      FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not,
      natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
      hasFree_foSingM, hasFree_foMemS, $ts,*])

local syntax "hfpx" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| hfpx [$ts,*]) =>
    `(tactic| simp (disch := omega) [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and,
      FOFormulaP.or, FOFormulaP.iff, FOFormulaP.not, foHullPP, foHullSP, foHullBP, foSubP,
      natEq_self, FOFormulaP.natEq_false_of_ne', toFormulaP_hasFree,
      hasFree_foSingM, hasFree_foPairM, hasFree_foKPairM, hasFree_foSubM,
      hasFree_foMemS, hasFree_foPairIn, hasFree_foEmpty, $ts,*])

private def hyp4P {Ax : FOFormulaP → Prop} {Γ : List FOFormulaP} {a b c d φ : FOFormulaP} :
    NDP Ax (a :: b :: c :: d :: φ :: Γ) φ :=
  NDP.weaken1 NDP.hyp3

private def wkHs_P {Γ : List FOFormulaP} {H φ : FOFormulaP} (hm : H ∈ Γ)
    (h : NDP AxPRaw [H] φ) : NDP AxPRaw Γ φ :=
  .impE (NDP.weakenNil (.impI h)) (NDP.hyp hm)

private def foEmpty_elim_P {Γ : List FOFormulaP} {e x : ℕ}
    (he : NDP AxPRaw Γ (toFormulaP (foEmpty e))) (hm : NDP AxPRaw Γ (.mem x e)) :
    NDP AxPRaw Γ .bot :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (SOps.foEmpty_elim' ND.hyp1 ND.hyp0)))) he) hm

private def foSingM_mem_self_P {Γ : List FOFormulaP} {w x : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) : NDP AxPRaw Γ (.mem x w) :=
  .impE (liftCGB2 (ND.impI (foSingM_mem_self (Ax := CGB2Ax) ND.hyp0))) hs

private def foSingM_eq_of_mem_P {Γ : List FOFormulaP} {w x z : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem z w)) :
    NDP AxPRaw Γ (.eq z x) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSingM_eq_of_mem (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs)
    hm

private def foSubM_elim_P {Γ : List FOFormulaP} {a b x : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSubM a b))) (hm : NDP AxPRaw Γ (.mem x a)) :
    NDP AxPRaw Γ (.mem x b) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_elim (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foSubM_of_sing_P {Γ : List FOFormulaP} {w x a : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem x a)) :
    NDP AxPRaw Γ (toFormulaP (foSubM w a)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foSubM_of_sing (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foMemS_intro_P {Γ : List FOFormulaP} {x y w : ℕ}
    (hs : NDP AxPRaw Γ (toFormulaP (foSingM w x))) (hm : NDP AxPRaw Γ (.mem w y)) :
    NDP AxPRaw Γ (toFormulaP (foMemS x y)) :=
  .impE (.impE (liftCGB2 (ND.impI (ND.impI (foMemS_intro (Ax := CGB2Ax) ND.hyp1 ND.hyp0)))) hs) hm

private def foMemS_elim_P {Γ : List FOFormulaP} {x y w : ℕ} {θ : FOFormulaP}
    (hΓ : ∀ χ ∈ Γ, χ.hasFree w = false) (hθ : θ.hasFree w = false)
    (hwx : w ≠ x) (hwy : w ≠ y)
    (hm : NDP AxPRaw Γ (toFormulaP (foMemS x y)))
    (hbody : NDP AxPRaw ((.and (toFormulaP (foSingM w x)) (.mem w y)) :: Γ) θ) :
    NDP AxPRaw Γ θ := by
  have hlift : ND CGB2Ax [] (.imp (foMemS x y) (.ex w (.and (foSingM w x) (.mem w y)))) :=
    ND.impI (foMemS_elim (fun χ hχ ↦ by
      cases hχ with
      | head => simp [hasFree_foMemS, natEq_false_of_ne hwx, natEq_false_of_ne hwy]
      | tail _ ht => cases ht)
      (by simp [FOFormula.hasFree, natEq_self])
      hwx hwy ND.hyp0 (ND.exI_same ND.hyp0))
  exact NDP.exE_free hΓ hθ (.impE (liftCGB2 hlift) hm) hbody

private def nd_empty_ex_P {Γ : List FOFormulaP} (e : ℕ) :
    NDP AxPRaw Γ (.ex e (toFormulaP (foEmpty e))) :=
  liftCGB2 (nd_empty_ex e)

private def nd_sing_ex_P {Γ : List FOFormulaP} {w x : ℕ} (hwx : w ≠ x) :
    NDP AxPRaw Γ (.ex w (toFormulaP (foSingM w x))) :=
  liftCGB2 (nd_sing_ex hwx)

private def nd_supply_P {Γ : List FOFormulaP} (U A t : ℕ) (hUA : U ≠ A) (htU : t ≠ U) (htA : t ≠
    A) :
    NDP AxPRaw Γ (.ex U (.and (toFormulaP (foSubM A U))
      (.all t (.not (toFormulaP (foSingM U t)))))) :=
  liftCGB2 (SOps.nd_supply U A t hUA htU htA)

structure Fam1P (ψ : ℕ → FOFormulaP) (K : ℕ) : Type where
  free : ∀ (a v : ℕ), K ≤ a → K ≤ v → a ≠ v → (ψ a).hasFree v = false
  congr : ∀ (a b : ℕ), K ≤ a → K ≤ b → NDP AxPRaw [] (.imp (.eq a b) (.iff (ψ a) (ψ b)))
  pred0 : ∀ a : ℕ, (ψ a).onlyPred0 = true

structure Fam2P (R : ℕ → ℕ → FOFormulaP) (K : ℕ) : Type where
  free : ∀ (a b v : ℕ), K ≤ a → K ≤ b → K ≤ v → v ≠ a → v ≠ b → (R a b).hasFree v = false
  congr : ∀ (a₁ a₂ b₁ b₂ : ℕ), K ≤ a₁ → K ≤ a₂ → K ≤ b₁ → K ≤ b₂ →
    NDP AxPRaw [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (R a₁ b₁) (R a₂ b₂))))
  pred0 : ∀ a b : ℕ, (R a b).onlyPred0 = true

private def psc_P {ψ : ℕ → FOFormulaP} {K : ℕ} (hψ : Fam1P ψ K) {Γ : List FOFormulaP} {a b : ℕ}
    (h1 : K ≤ a) (h2 : K ≤ b) (h : NDP AxPRaw Γ (.eq a b)) : NDP AxPRaw Γ (.iff (ψ a) (ψ b)) :=
  .impE (NDP.weakenNil (hψ.congr a b h1 h2)) h

private def rcg_P {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K) {Γ : List FOFormulaP}
    {a₁ a₂ b₁ b₂ : ℕ} (h1 : K ≤ a₁) (h2 : K ≤ a₂) (h3 : K ≤ b₁) (h4 : K ≤ b₂)
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (R a₁ b₁) (R a₂ b₂)) :=
  .impE (.impE (NDP.weakenNil (hR.congr a₁ a₂ b₁ b₂ h1 h2 h3 h4)) ha) hb

/-! ### 4a. `nd_sgen_P` -/

def sgenPhiP (R : ℕ → ℕ → FOFormulaP) (T U e w' y' t q : ℕ) : FOFormulaP :=
  .or (.and (.eq t U) (.eq q e))
    (.ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM q w')) (.ex y' (.and (R w' y') (toFormulaP
      (foSingM t y')))))))

def sgenC1P (R : ℕ → ℕ → FOFormulaP) (T C w y : ℕ) : FOFormulaP :=
  .all w (.imp (.mem w T) (.imp (.ex y (R w y)) (.ex y (.and (toFormulaP (foMemS y C)) (R w y)))))

def sgenC2P (R : ℕ → ℕ → FOFormulaP) (T C w y : ℕ) : FOFormulaP :=
  .all y (.imp (toFormulaP (foMemS y C)) (.ex w (.and (.mem w T) (R w y))))

private theorem sgenPhiP_onlyPred0 (R : ℕ → ℕ → FOFormulaP) (hR0 : ∀ a b, (R a b).onlyPred0 = true)
    (T U e w' y' t q : ℕ) : (sgenPhiP R T U e w' y' t q).onlyPred0 = true := by
  simp [sgenPhiP, FOFormulaP.onlyPred0, hR0]

private theorem sgenPhiP_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T U e w' y' t q v : ℕ}
    (hvt : v ≠ t) (hvU : v ≠ U) (hvq : v ≠ q) (hve : v ≠ e) (hvT : v ≠ T)
    (hvK : K ≤ v) (hw'K : K ≤ w') (hy'K : K ≤ y') :
    (sgenPhiP R T U e w' y' t q).hasFree v = false := by
  by_cases hvw' : v = w'
  · subst hvw'; hfpx [sgenPhiP]
  · by_cases hvy' : v = y'
    · subst hvy'; hfpx [sgenPhiP]
    · hfpx [sgenPhiP, hR.free]

private theorem sgenC1P_hasFree_of {R : ℕ → ℕ → FOFormulaP} {T C w y v : ℕ}
    (hvT : v ≠ T) (hvC : v ≠ C)
    (hR : v = w ∨ v = y ∨ (R w y).hasFree v = false) :
    (sgenC1P R T C w y).hasFree v = false := by
  by_cases hvw : v = w
  · subst hvw; simp [sgenC1P, FOFormulaP.hasFree, natEq_self]
  · by_cases hvy : v = y
    · subst hvy; simp [sgenC1P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
        natEq_self, FOFormulaP.natEq_false_of_ne' hvT]
    · rcases hR with rfl | rfl | hRw
      · exact absurd rfl hvw
      · exact absurd rfl hvy
      · simp [sgenC1P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
          FOFormulaP.natEq_false_of_ne' hvw, FOFormulaP.natEq_false_of_ne' hvT,
          FOFormulaP.natEq_false_of_ne' hvy, toFormulaP_hasFree, hasFree_foMemS,
          FOFormulaP.natEq_false_of_ne' hvC, hRw]

private theorem sgenC2P_hasFree_of {R : ℕ → ℕ → FOFormulaP} {T C w y v : ℕ}
    (hvT : v ≠ T) (hvC : v ≠ C)
    (hR : v = w ∨ v = y ∨ (R w y).hasFree v = false) :
    (sgenC2P R T C w y).hasFree v = false := by
  by_cases hvy : v = y
  · subst hvy; simp [sgenC2P, FOFormulaP.hasFree, natEq_self]
  · by_cases hvw : v = w
    · subst hvw; simp [sgenC2P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not,
        natEq_self, toFormulaP_hasFree, hasFree_foMemS,
        FOFormulaP.natEq_false_of_ne' hvy, FOFormulaP.natEq_false_of_ne' hvC]
    · rcases hR with rfl | rfl | hRw
      · exact absurd rfl hvw
      · exact absurd rfl hvy
      · simp [sgenC2P, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
          FOFormulaP.natEq_false_of_ne' hvy, toFormulaP_hasFree, hasFree_foMemS,
          FOFormulaP.natEq_false_of_ne' hvC, FOFormulaP.natEq_false_of_ne' hvw,
          FOFormulaP.natEq_false_of_ne' hvT, hRw]

private theorem sgenC1P_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T C w y v : ℕ} (hvw : v ≠ w) (hvT : v ≠ T) (hvy : v ≠ y) (hvC : v ≠ C)
    (hvK : K ≤ v) (hwK : K ≤ w) (hyK : K ≤ y) :
    (sgenC1P R T C w y).hasFree v = false :=
  sgenC1P_hasFree_of hvT hvC (Or.inr (Or.inr (hR.free w y v hwK hyK hvK hvw hvy)))

private theorem sgenC2P_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T C w y v : ℕ} (hvy : v ≠ y) (hvC : v ≠ C) (hvw : v ≠ w) (hvT : v ≠ T)
    (hvK : K ≤ v) (hwK : K ≤ w) (hyK : K ≤ y) :
    (sgenC2P R T C w y).hasFree v = false :=
  sgenC2P_hasFree_of hvT hvC (Or.inr (Or.inr (hR.free w y v hwK hyK hvK hvw hvy)))

private def sgenPhiP_congr_t {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (_hR : Fam2P R K)
    (T U e w' y' : ℕ) {t₁ t₂ q : ℕ}
    (h1 : t₁ ≠ w') (h2 : t₂ ≠ w') (h3 : t₁ ≠ y') (h4 : t₂ ≠ y') :
    NDP AxPRaw [] (.imp (.eq t₁ t₂) (.iff (sgenPhiP R T U e w' y' t₁ q)
      (sgenPhiP R T U e w' y' t₂ q))) :=
  .impI (Hull.orCongrG (Hull.andCongrG (eqCongrIff_P NDP.hyp0 (.eqRefl U)) (NDP.iffRefl _))
    (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h1.symm,
          FOFormulaP.natEq_false_of_ne' h2.symm]
      | tail _ ht => cases ht) (Hull.andCongrG (NDP.iffRefl _) (Hull.andCongrG (NDP.iffRefl _)
      (exCongr_free_P (fun χ hχ ↦ by cases hχ with
        | head =>
          simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h3.symm,
            FOFormulaP.natEq_false_of_ne' h4.symm]
        | tail _ ht =>
          cases ht) (Hull.andCongrG (NDP.iffRefl _) (foSingM_congrP NDP.hyp0 (.eqRefl y'))))))))

private def sgenPhiP_congr_q {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (_hR : Fam2P R K)
    (T U e w' y' : ℕ) {t q₁ q₂ : ℕ} (h1 : q₁ ≠ w') (h2 : q₂ ≠ w') :
    NDP AxPRaw [] (.imp (.eq q₁ q₂) (.iff (sgenPhiP R T U e w' y' t q₁)
      (sgenPhiP R T U e w' y' t q₂))) :=
  .impI (Hull.orCongrG (Hull.andCongrG (NDP.iffRefl _) (eqCongrIff_P NDP.hyp0 (.eqRefl e)))
    (exCongr_free_P (fun χ hχ ↦ by cases hχ with
      | head =>
        simp [FOFormulaP.hasFree, FOFormulaP.natEq_false_of_ne' h1.symm,
          FOFormulaP.natEq_false_of_ne' h2.symm]
      | tail _ ht => cases ht) (Hull.andCongrG (NDP.iffRefl _)
      (Hull.andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl w')) (NDP.iffRefl _)))))

private def sgenHsP (R : ℕ → ℕ → FOFormulaP) (T U e tb c d h w' y' : ℕ) : FOFormulaP :=
  .and (toFormulaP (foEmpty e)) (.and (.and (toFormulaP (foSubM T U))
    (.all tb (.not (toFormulaP (foSingM U tb)))))
    (.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h)
      (foHullBP (sgenPhiP R T U e w' y' d e) c d)))

private theorem sgenHsP_hasFree {R : ℕ → ℕ → FOFormulaP} {K : ℕ} (hR : Fam2P R K)
    {T U e tb c d h w' y' v : ℕ}
    (hve : v ≠ e) (hvT : v ≠ T) (hvU : v ≠ U) (hvtb : v ≠ tb) (hvc : v ≠ c)
    (hvK : K ≤ v) (hw'K : K ≤ w') (hy'K : K ≤ y') :
    (sgenHsP R T U e tb c d h w' y').hasFree v = false := by
  by_cases hvd : v = d
  · subst hvd
    by_cases hvh : v = h <;> hfpx [sgenHsP]
  · by_cases hvh : v = h
    · subst hvh
      have hs := sgenPhiP_hasFree hR hvd hvU hve hve hvT hvK hw'K hy'K
      hfpx [sgenHsP, hs]
    · have hs1 := sgenPhiP_hasFree hR hvd hvU hvh hve hvT hvK hw'K hy'K
      have hs2 := sgenPhiP_hasFree hR hvd hvU hve hve hvT hvK hw'K hy'K
      hfpx [sgenHsP, hs1, hs2]

private def nd_sgen_P_aux {Γ : List FOFormulaP} (R : ℕ → ℕ →
    FOFormulaP) (K T C w y B c : ℕ) (hR : Fam2P R K)
    (hT : T < K) (hC : K ≤ C) (hw : K ≤ w) (hy : K ≤ y) (hCw : C ≠ w) (hCy : C ≠ y) (hwy : w ≠ y)
    (hBK : K ≤ B) (hBT : T < B) (hBC : C < B) (hBw : w < B) (hBy : y < B)
    (hcB : B + 9 < c) (hcFr : (sgenPhiP R T (B + 1) B (B + 5) (B + 6) (B + 3) (B + 4)).freshVar ≤
      c) :
    NDP AxPRaw Γ (.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))) := by
  let e := B
  let U := B + 1
  let tb := B + 2
  let d := B + 3
  let h := B + 4
  let w' := B + 5
  let y' := B + 6
  let p := B + 7
  let sy := B + 8
  have hGoal_free : ∀ {v : ℕ}, B ≤ v →
      (FOFormulaP.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))).hasFree v = false := by
    intro v hv
    have hvC : v ≠ C := by omega
    have hvT : v ≠ T := by omega
    have hvw : v ≠ w := by omega
    have hvy : v ≠ y := by omega
    have hvK : K ≤ v := by omega
    simp [FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.and, FOFormulaP.not,
      FOFormulaP.natEq_false_of_ne' hvC,
      sgenC1P_hasFree hR hvw hvT hvy hvC hvK hw hy,
      sgenC2P_hasFree hR hvy hvC hvw hvT hvK hw hy]
  apply NDP.weakenNil
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega)) (nd_empty_ex_P e) ?_
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega))
    (nd_supply_P U T tb (by omega) (by omega) (by omega)) ?_
  have hhull :
    NDP AxPRaw [.and (toFormulaP (foSubM T U)) (.all tb (.not (toFormulaP (foSingM U tb)))),
    toFormulaP (foEmpty e)]
      (.ex c (.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h) (foHullBP
        (sgenPhiP R T U e w' y' d e) c d))) :=
    hull_seed_P _ _ c d h e (sgenPhiP_onlyPred0 R hR.pred0 _ _ _ _ _ _ _)
      (FOFormulaP.predLenOK_always _)
      (FOFormulaP.usesVar_of_ge_freshVar _ hcFr)
      (sgenPhiP_congr_q hR T U e w' y' (by omega) (by omega))
      (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine NDP.exE_free (by hfp0) (hGoal_free (by omega)) hhull ?_
  let Hs : FOFormulaP := sgenHsP R T U e tb c d h w' y'
  have hHs :
    NDP AxPRaw [.and (foHullPP (sgenPhiP R T U e w' y' d h) c d h) (foHullBP
    (sgenPhiP R T U e w' y' d e) c d),
      .and (toFormulaP (foSubM T U)) (.all tb (.not (toFormulaP (foSingM U tb)))),
        toFormulaP (foEmpty e)] Hs :=
    NDP.andI NDP.hyp2 (NDP.andI NDP.hyp1 NDP.hyp0)
  refine .impE (NDP.weakenNil (show NDP AxPRaw [] (.imp Hs _) from .impI ?_)) hHs
  have hE : NDP AxPRaw [Hs] (toFormulaP (foEmpty e)) := NDP.andEL NDP.hyp0
  have hSL : NDP AxPRaw [Hs] (toFormulaP (foSubM T U)) := NDP.andEL (NDP.andEL (NDP.andER NDP.hyp0))
  have hSR : NDP AxPRaw [Hs] (.all tb (.not (toFormulaP (foSingM U tb)))) :=
    NDP.andER (NDP.andEL (NDP.andER NDP.hyp0))
  have hP : NDP AxPRaw [Hs] (foHullPP (sgenPhiP R T U e w' y' d h) c d h) :=
    NDP.andEL (NDP.andER (NDP.andER NDP.hyp0))
  have hBe : NDP AxPRaw [Hs] (foHullBP (sgenPhiP R T U e w' y' d e) c d) :=
    NDP.andER (NDP.andER (NDP.andER NDP.hyp0))
  have hHs_d : Hs.hasFree d = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_h : Hs.hasFree h = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_w' : Hs.hasFree w' = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_y' : Hs.hasFree y' = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_p : Hs.hasFree p = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_sy : Hs.hasFree sy = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hHs_w : Hs.hasFree w = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) hw (by omega)
      (by omega)
  have hHs_y : Hs.hasFree y = false :=
    sgenHsP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega)
      (by omega)
  have hR_wy_p : (R w y).hasFree p = false := hR.free w y p hw hy (by omega) (by omega) (by omega)
  have hR_wy_sy : (R w y).hasFree sy = false :=
    hR.free w y sy hw hy (by omega) (by omega) (by omega)
  have hR_wy_h : (R w y).hasFree h = false := hR.free w y h hw hy (by omega) (by omega) (by omega)
  have hR_wy_d : (R w y).hasFree d = false := hR.free w y d hw hy (by omega) (by omega) (by omega)
  have hR_wy_w' : (R w y).hasFree w' = false :=
    hR.free w y w' hw hy (by omega) (by omega) (by omega)
  have hR_wy_y' : (R w y).hasFree y' = false :=
    hR.free w y y' hw hy (by omega) (by omega) (by omega)
  have hR_wy'_y : (R w y').hasFree y = false := hR.free w y' y hw (by omega) hy hwy.symm (by omega)
  have hR_wy'_w' : (R w y').hasFree w' = false :=
    hR.free w y' w' hw (by omega) (by omega) (by omega) (by omega)
  have hR_w'y_w : (R w' y).hasFree w = false := hR.free w' y w (by omega) hy hw (by omega) hwy
  have hR_w'y'_w : (R w' y').hasFree w = false :=
    hR.free w' y' w (by omega) (by omega) hw (by omega) (by omega)
  have hR_w'y'_y : (R w' y').hasFree y = false :=
    hR.free w' y' y (by omega) (by omega) hy (by omega) (by omega)
  have hR_wy_C : (R w y).hasFree C = false := hR.free w y C hw hy hC hCw hCy
  have hUc : NDP AxPRaw [Hs] (.mem U c) := by
    have hex : NDP AxPRaw [Hs] (.ex d (sgenPhiP R T U e w' y' d e)) :=
      exI_via_eq_P (x := d) (y := U) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (NDP.orIL (NDP.andI (.eqRefl U) (.eqRefl e)))
    refine NDP.exE_free (by hfpa [hHs_d]) (by hfpa []) (hullB_elim_P hBe hex) ?_
    refine NDP.orE (NDP.andEL NDP.hyp0) (NDP.eqMemLE (NDP.andEL NDP.hyp0) (NDP.andER NDP.hyp1)) ?_
    have hPhi_de_w' : (sgenPhiP R T U e w' y' d e).hasFree w' = false :=
      sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    refine NDP.exE_free (by hfpa [hHs_w', hPhi_de_w']) (by hfpa []) NDP.hyp0 ?_
    exact NDP.efqE (foEmpty_elim_P (wkHs_P (by simp) hE) (foSingM_mem_self_P (NDP.andEL
      (NDP.andER NDP.hyp0))))
  have hC1 : NDP AxPRaw [Hs] (sgenC1P R T c w y) := by
    refine NDP.allI_free (by hfpa [hHs_w]) (.impI (.impI ?_))
    refine NDP.exE_free (by hfpa [hHs_p, hR_wy_p]) (by hfpa [hR_wy_p]) (nd_sing_ex_P (w := p)
      (x := w) (by omega)) ?_
    have hsub : NDP AxPRaw [toFormulaP (foSingM p w), .ex y (R w y), .mem w T,
      Hs] (toFormulaP (foSubM p U)) :=
      foSubM_of_sing_P NDP.hyp0 (foSubM_elim_P (wkHs_P (by simp) hSL) NDP.hyp2)
    have hBp : NDP AxPRaw [toFormulaP (foSingM p w), .ex y (R w y), .mem w T,
      Hs] (foHullBP (sgenPhiP R T U e w' y' d p) c d) :=
      hullP_hullB'_P _ _ (u := U) (sgenPhiP_congr_q hR T U e w' y' (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (wkHs_P (by simp) hP) (wkHs_P (by simp) hUc) hsub
    refine NDP.exE_free (by hfpa [hHs_y]) (by hfpa []) NDP.hyp1 ?_
    refine NDP.exE_free (by hfpa [hHs_sy, hR_wy_sy]) (by hfpa [hR_wy_sy]) (nd_sing_ex_P (w := sy)
      (x := y) (by omega)) ?_
    have hY : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w), .ex y (R w y),
      .mem w T, Hs]
        (.ex y' (.and (R w y') (toFormulaP (foSingM sy y')))) :=
      exI_via_eq_P (x := y') (y := y)
        (.impI (Hull.andCongrG (rcg_P hR (by omega) (by omega) (by omega) (by omega)
          (.eqRefl w) NDP.hyp0)
          (foSingM_congrP (.eqRefl sy) NDP.hyp0))) (by hfpa [hR_wy_y']) (NDP.andI NDP.hyp1 NDP.hyp0)
    have hW : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w), .ex y (R w y),
      .mem w T, Hs]
        (.ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM p w'))
          (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y'))))))) :=
      exI_via_eq_P (x := w') (y := w)
        (.impI (Hull.andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl T)) (Hull.andCongrG (foSingM_congrP
          (.eqRefl p) NDP.hyp0)
          (exCongr_free_P (by hfpa []) (Hull.andCongrG
            (rcg_P hR (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y'))
              (NDP.iffRefl _))))))
        (by hfpa [hR_wy'_w']) (NDP.andI hyp4P (NDP.andI NDP.hyp2 hY))
    have hex : NDP AxPRaw [toFormulaP (foSingM sy y), R w y, toFormulaP (foSingM p w),
      .ex y (R w y), .mem w T, Hs]
        (.ex d (sgenPhiP R T U e w' y' d p)) :=
      exI_via_eq_P (x := d) (y := sy) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega)
        (by omega) (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (NDP.orIR hW)
    refine NDP.exE_free (by hfpa [hHs_d, hR_wy_d]) (by hfpa [hR_wy_d]) (hullB_elim_P (NDP.weaken1
      (NDP.weaken1 hBp)) hex) ?_
    refine NDP.orE (NDP.andEL NDP.hyp0) ?_ ?_
    · exact NDP.efqE (foEmpty_elim_P (wkHs_P (by simp) hE) (NDP.eqMemRE (NDP.andER NDP.hyp0)
        (foSingM_mem_self_P hyp4P)))
    · have hPhi_dp_w' : (sgenPhiP R T U e w' y' d p).hasFree w' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      have hPhi_dp_y' : (sgenPhiP R T U e w' y' d p).hasFree y' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      refine NDP.exE_free (by hfpa [hHs_w', hPhi_dp_w', hR_wy_w']) (by hfpa [hR_wy_w']) NDP.hyp0 ?_
      refine NDP.exE_free (by hfpa [hHs_y', hPhi_dp_y', hR_wy_y']) (by hfpa [hR_wy_y'])
        (NDP.andER (NDP.andER NDP.hyp0)) ?_
      have hw'w : NDP AxPRaw [.and (R w' y') (toFormulaP (foSingM d y')),
          .and (.mem w' T) (.and (toFormulaP (foSingM p w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM d y'))))),
          .ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM p w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM d y')))))),
          .and (sgenPhiP R T U e w' y' d p) (.mem d c), toFormulaP (foSingM sy y), R w y,
            toFormulaP (foSingM p w), .ex y (R w y),
          .mem w T, Hs] (.eq w' w) :=
        foSingM_eq_of_mem_P (NDP.weaken1 (NDP.weaken1 hyp4P)) (foSingM_mem_self_P
          (NDP.andEL (NDP.andER NDP.hyp1)))
      have hR' :=
        NDP.impE (NDP.iffEL (rcg_P hR (by omega) (by omega) (by omega) (by omega) hw'w
        (.eqRefl y')))
        (NDP.andEL NDP.hyp0)
      exact exI_via_eq_P (x := y) (y := y')
        (.impI (Hull.andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl c))
          (rcg_P hR (by omega) (by omega) (by omega) (by omega) (.eqRefl w) NDP.hyp0)))
        (by hfpa [hR_wy'_y]) (NDP.andI (foMemS_intro_P (NDP.andER NDP.hyp0) (NDP.andER NDP.hyp3))
          hR')
  have hC2 : NDP AxPRaw [Hs] (sgenC2P R T c w y) := by
    refine NDP.allI_free (by hfpa [hHs_y]) (.impI ?_)
    refine foMemS_elim_P (w := sy) (by hfpa [hHs_sy]) (by hfpa [hR_wy_sy]) (by omega)
      (by omega) NDP.hyp0 ?_
    have hex : NDP AxPRaw [.and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
      Hs] (.ex h (sgenPhiP R T U e w' y' sy h)) :=
      hullP_upper'_P _ _ (u := sy) (sgenPhiP_congr_t hR T U e w' y' (by omega) (by omega) (by omega)
        (by omega))
        (sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (wkHs_P (by simp) hP) (NDP.andER NDP.hyp0)
    refine NDP.exE_free (by hfpa [hHs_h]) (by hfpa [hR_wy_h]) hex ?_
    refine NDP.orE NDP.hyp0 ?_ ?_
    · have hUy : NDP AxPRaw [.and (.eq sy U) (.eq h e), sgenPhiP R T U e w' y' sy h,
          .and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
            Hs] (toFormulaP (foSingM U y)) :=
        .impE (NDP.iffEL (foSingM_congrP (NDP.andEL NDP.hyp0) (.eqRefl y))) (NDP.andEL NDP.hyp2)
      have hn : NDP AxPRaw [.and (.eq sy U) (.eq h e), sgenPhiP R T U e w' y' sy h,
          .and (toFormulaP (foSingM sy y)) (.mem sy c), toFormulaP (foMemS y c),
            Hs] (.not (toFormulaP (foSingM U y))) :=
        allE_via_eq_P (x := tb) (y := y)
          (.impI (NDP.notCongr (foSingM_congrP (.eqRefl U) NDP.hyp0)))
          (by hfpa []) (wkHs_P (by simp) hSR)
      exact NDP.efqE (NDP.notE hn hUy)
    · have hPhi_sy_w' : (sgenPhiP R T U e w' y' sy h).hasFree w' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      have hPhi_sy_y' : (sgenPhiP R T U e w' y' sy h).hasFree y' = false :=
        sgenPhiP_hasFree hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      refine NDP.exE_free (by hfpa [hHs_w', hPhi_sy_w']) (by hfpa [hR_wy_w']) NDP.hyp0 ?_
      refine NDP.exE_free (by hfpa [hHs_y', hPhi_sy_y']) (by hfpa [hR_wy_y']) (NDP.andER
        (NDP.andER NDP.hyp0)) ?_
      have hy'y : NDP AxPRaw [.and (R w' y') (toFormulaP (foSingM sy y')),
          .and (.mem w' T) (.and (toFormulaP (foSingM h w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y'))))),
          .ex w' (.and (.mem w' T) (.and (toFormulaP (foSingM h w'))
            (.ex y' (.and (R w' y') (toFormulaP (foSingM sy y')))))),
          sgenPhiP R T U e w' y' sy h, .and (toFormulaP (foSingM sy y)) (.mem sy c),
            toFormulaP (foMemS y c), Hs] (.eq y' y) :=
        foSingM_eq_of_mem_P (NDP.andEL hyp4P) (foSingM_mem_self_P (NDP.andER NDP.hyp0))
      have hR' :=
        NDP.impE (NDP.iffEL (rcg_P hR (by omega) (by omega) (by omega) (by omega)
        (.eqRefl w') hy'y))
        (NDP.andEL NDP.hyp0)
      exact exI_via_eq_P (x := w) (y := w')
        (.impI (Hull.andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl T))
          (rcg_P hR (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
        (by hfpa [hR_w'y_w]) (NDP.andI (NDP.andEL NDP.hyp1) hR')
  exact exI_via_eq_P (x := C) (y := c)
    (.impI (Hull.andCongrG
      (allCongr_free_P (by hfpa [hR_wy_C]) (NDP.impCongr (NDP.iffRefl _) (NDP.impCongr
        (NDP.iffRefl _)
        (exCongr_free_P (by hfpa [hR_wy_C]) (Hull.andCongrG (foMemS_congrP (.eqRefl y) NDP.hyp0)
          (NDP.iffRefl _))))))
      (allCongr_free_P (by hfpa [hR_wy_C]) (NDP.impCongr (foMemS_congrP (.eqRefl y) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by
      have hC_ne_c : C ≠ c := by omega
      have hC_ne_T : C ≠ T := by omega
      change ((sgenC1P R T c w y).and (sgenC2P R T c w y)).hasFree C = false
      simp [FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
        sgenC1P_hasFree hR hCw hC_ne_T hCy hC_ne_c hC hw hy,
        sgenC2P_hasFree hR hCy hC_ne_c hCw hC_ne_T hC hw hy]) (NDP.andI hC1 hC2)

private def nd_sgen_P {Γ : List FOFormulaP} (R : ℕ → ℕ →
    FOFormulaP) (K T C w y : ℕ) (hR : Fam2P R K)
    (hT : T < K) (hC : K ≤ C) (hw : K ≤ w) (hy : K ≤ y) (hCw : C ≠ w) (hCy : C ≠ y) (hwy : w ≠ y) :
    NDP AxPRaw Γ (.ex C (.and (sgenC1P R T C w y) (sgenC2P R T C w y))) :=
  let B := max (max K T) (max C (max w y)) + 1
  let c := max (B + 9) (sgenPhiP R T (B + 1) B (B + 5) (B + 6) (B + 3) (B + 4)).freshVar + 1
  nd_sgen_P_aux R K T C w y B c hR hT hC hw hy hCw hCy hwy
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 4b. `kit_coll_P` -/

def collRP (θ : ℕ → ℕ → FOFormulaP) (u₀ : ℕ) : ℕ → ℕ → FOFormulaP := fun a b ↦
  .ex u₀ (.and (toFormulaP (foSingM a u₀)) (θ u₀ b))

private theorem collRP_hasFree {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K)
    {u₀ a b v : ℕ} (hva : v ≠ a) (hvb : v ≠ b) (hvK : K ≤ v) (hu₀K : K ≤ u₀) (hbK : K ≤ b) :
    (collRP θ u₀ a b).hasFree v = false := by
  by_cases hvu : v = u₀
  · subst hvu; hfpx [collRP]
  · hfpx [collRP, hθ.free]

private def cRc_P {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K) (u₀ : ℕ) (hu₀ : K ≤ u₀)
    {Γ : List FOFormulaP} {a₁ a₂ b₁ b₂ : ℕ}
    (ha1 : a₁ ≠ u₀) (ha2 : a₂ ≠ u₀) (hb1 : b₁ ≠ u₀) (hb2 : b₂ ≠ u₀) (hb1K : K ≤ b₁) (hb2K : K ≤ b₂)
    (ha : NDP AxPRaw Γ (.eq a₁ a₂)) (hb : NDP AxPRaw Γ (.eq b₁ b₂)) :
    NDP AxPRaw Γ (.iff (collRP θ u₀ a₁ b₁) (collRP θ u₀ a₂ b₂)) := by
  have h :
    NDP AxPRaw [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (collRP θ u₀ a₁ b₁)
    (collRP θ u₀ a₂ b₂)))) :=
    .impI (.impI (exCongr_free_P (by hfpx [hθ.free]) (Hull.andCongrG (foSingM_congrP NDP.hyp1
      (.eqRefl u₀))
      (rcg_P hθ hu₀ hu₀ hb1K hb2K (.eqRefl u₀) NDP.hyp0))))
  exact .impE (.impE (NDP.weakenNil h) ha) hb

private def fam2_collRP {θ : ℕ → ℕ → FOFormulaP} {K : ℕ} (hθ : Fam2P θ K) (u₀ K' : ℕ)
    (hu₀ : K ≤ u₀) (hK' : u₀ < K') : Fam2P (collRP θ u₀) K' where
  free a b v _ _ hv h1 h2 := by hfpx [collRP, hθ.free]
  congr _ _ _ _ h1 h2 h3 h4 :=
    .impI (.impI (cRc_P hθ u₀ hu₀ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) NDP.hyp1 NDP.hyp0))
  pred0 a b := by simp [collRP, hθ.pred0]

private def kit_coll_P_aux (Γ : List FOFormulaP) (θ : ℕ → ℕ →
    FOFormulaP) (K Bv A u y B : ℕ) (hθ : Fam2P θ K)
    (hBK : K ≤ Bv) (huK : K ≤ u) (hyK : K ≤ y) (hBu : Bv ≠ u) (hBy : Bv ≠ y) (huy : u ≠ y)
    (hAB : A ≠ Bv) (hAu : A ≠ u) (hAy : A ≠ y)
    (hB_K : K ≤ B) (hB_A : A < B) (hB_Bv : Bv < B) (hB_u : u < B) (hB_y : y < B) :
    NDP AxPRaw Γ (.imp (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y))))
      (.ex Bv (.and (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y Bv))
        (θ u y)))))
        (.all y (.imp (toFormulaP (foMemS y Bv)) (.ex u (.and (toFormulaP (foMemS u A))
          (θ u y)))))))) := by
  let u₀ := B
  let K' := B + 1
  let c := K'
  let w := K' + 1
  let yv := K' + 2
  let ww := K' + 3
  let hC := fam2_collRP hθ u₀ K' (by omega) (by omega)
  let Hgen : FOFormulaP := .and (sgenC1P (collRP θ u₀) A c w yv) (sgenC2P (collRP θ u₀) A c w yv)
  have hc_K : K ≤ c := by omega
  have hu0_K : K ≤ u₀ := by omega
  have hw_K : K ≤ w := by omega
  have hyv_K : K ≤ yv := by omega
  have hww_K : K ≤ ww := by omega
  have hHgen_free : ∀ {v : ℕ}, K ≤ v → v ≠ A → v ≠ c → Hgen.hasFree v = false := by
    intro v hvK hvA hvc
    have hcr : v = w ∨ v = yv ∨ (collRP θ u₀ w yv).hasFree v = false := by
      by_cases hvw : v = w
      · exact Or.inl hvw
      · by_cases hvyv : v = yv
        · exact Or.inr (Or.inl hvyv)
        · exact Or.inr (Or.inr (collRP_hasFree hθ hvw hvyv hvK hu0_K hyv_K))
    simp [Hgen, FOFormulaP.hasFree, FOFormulaP.and, FOFormulaP.not,
      sgenC1P_hasFree_of hvA hvc hcr, sgenC2P_hasFree_of hvA hvc hcr]
  have hHgen_u : Hgen.hasFree u = false := hHgen_free huK hAu.symm (by omega)
  have hHgen_ww : Hgen.hasFree ww = false := hHgen_free hww_K (by omega) (by omega)
  have hHgen_y : Hgen.hasFree y = false := hHgen_free hyK hAy.symm (by omega)
  have hHgen_yv : Hgen.hasFree yv = false := hHgen_free hyv_K (by omega) (by omega)
  have hHgen_u0 : Hgen.hasFree u₀ = false := hHgen_free hu0_K (by omega) (by omega)
  have hHgen_w : Hgen.hasFree w = false := hHgen_free hw_K (by omega) (by omega)
  have hColl_w_yv_u0 : (collRP θ u₀ w yv).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_ww_yv_u0 : (collRP θ u₀ ww yv).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_w_y_u0 : (collRP θ u₀ w y).hasFree u₀ = false := by
    simp [collRP, FOFormulaP.hasFree, FOFormulaP.ex, FOFormulaP.not, natEq_self]
  have hColl_ww_y_yv : (collRP θ u₀ ww y).hasFree yv = false :=
    collRP_hasFree hθ (by omega) (by omega) hyv_K hu0_K hyK
  have hColl_w_y_yv : (collRP θ u₀ w y).hasFree yv = false :=
    collRP_hasFree hθ (by omega) (by omega) hyv_K hu0_K hyK
  have hColl_ww_yv_w : (collRP θ u₀ ww yv).hasFree w = false :=
    collRP_hasFree hθ (by omega) (by omega) hw_K hu0_K hyv_K
  apply NDP.weakenNil
  refine .impI ?_
  refine NDP.exE_free (by hfpx [hθ.free]) (by hfpx [hθ.free])
    (nd_sgen_P (collRP θ u₀) K' A c w yv hC (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  have hC1 : NDP AxPRaw [Hgen,
      .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
      (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y c)) (θ u y))))) :=
        by
    refine NDP.allI_free (by hfpx [hHgen_u]) (.impI ?_)
    refine foMemS_elim_P (w := ww) (by hfpx [hHgen_ww, hθ.free])
      (by hfpx [hθ.free]) (by omega) (by omega) NDP.hyp0 ?_
    have h1 : NDP AxPRaw [.and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
        (.imp (.mem ww A) (.imp (.ex yv (collRP θ u₀ ww yv))
          (.ex yv (.and (toFormulaP (foMemS yv c)) (collRP θ u₀ ww yv))))) :=
      allE_via_eq_P (x := w) (y := ww)
        (.impI (NDP.impCongr (memCongrIff_P NDP.hyp0 (.eqRefl A))
          (NDP.impCongr (exCongr_free_P (by hfpx [collRP_hasFree hθ])
              (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                NDP.hyp0 (.eqRefl yv)))
            (exCongr_free_P (by hfpx [collRP_hasFree hθ]) (Hull.andCongrG (NDP.iffRefl _)
              (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
                NDP.hyp0 (.eqRefl yv)))))))
        (by hfpx [hColl_ww_yv_w]) (NDP.andEL NDP.hyp2)
    have hθex : NDP AxPRaw [.and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.ex y (θ u y)) :=
      .impE (NDP.allE_same_any NDP.hyp3) NDP.hyp1
    refine NDP.exE_free (by hfpx [hHgen_y, hθ.free]) (by hfpx [hθ.free]) hθex ?_
    have hexR : NDP AxPRaw [θ u y, .and (toFormulaP (foSingM ww u)) (.mem ww A),
      toFormulaP (foMemS u A),
        Hgen,
          .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.ex yv (collRP θ u₀ ww yv)) :=
      exI_via_eq_P (x := yv) (y := y)
        (.impI (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
          (.eqRefl ww) NDP.hyp0))
        (by hfpx [hColl_ww_y_yv])
        (exI_via_eq_P (x := u₀) (y := u)
          (.impI (Hull.andCongrG (foSingM_congrP (.eqRefl ww) NDP.hyp0)
            (rcg_P hθ (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
          (by hfpx [hθ.free]) (NDP.andI (NDP.andEL NDP.hyp1) NDP.hyp0))
    refine NDP.exE_free (by hfpx [hHgen_yv, hθ.free]) (by hfpx [hθ.free])
      (.impE (.impE (NDP.weaken1 h1) (NDP.andER NDP.hyp1)) hexR) ?_
    refine NDP.exE_free (by hfpx [hHgen_u0, hColl_ww_yv_u0, hθ.free]) (by hfpx [hθ.free])
      (NDP.andER NDP.hyp0) ?_
    have hu₀u : NDP AxPRaw [.and (toFormulaP (foSingM ww u₀)) (θ u₀ yv),
        .and (toFormulaP (foMemS yv c)) (collRP θ u₀ ww yv),
        θ u y, .and (toFormulaP (foSingM ww u)) (.mem ww A), toFormulaP (foMemS u A),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))] (.eq u₀ u) :=
      foSingM_eq_of_mem_P (NDP.andEL NDP.hyp3) (foSingM_mem_self_P (NDP.andEL NDP.hyp0))
    have hθu :=
      NDP.impE (NDP.iffEL (rcg_P hθ (by omega) (by omega) (by omega) (by omega) hu₀u (.eqRefl yv)))
      (NDP.andER NDP.hyp0)
    exact exI_via_eq_P (x := y) (y := yv)
      (.impI (Hull.andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl c))
        (rcg_P hθ (by omega) (by omega) (by omega) (by omega) (.eqRefl u) NDP.hyp0)))
      (by hfpx [hθ.free]) (NDP.andI (NDP.andEL NDP.hyp1) hθu)
  have hC2 : NDP AxPRaw [Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
      (.all y (.imp (toFormulaP (foMemS y c)) (.ex u (.and (toFormulaP (foMemS u A)) (θ u y))))) :=
        by
    refine NDP.allI_free (by hfpx [hHgen_y]) (.impI ?_)
    have h2 : NDP AxPRaw [toFormulaP (foMemS y c),
        Hgen, .all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y)))]
        (.imp (toFormulaP (foMemS y c)) (.ex w (.and (.mem w A) (collRP θ u₀ w y)))) :=
      allE_via_eq_P (x := yv) (y := y)
        (.impI (NDP.impCongr (foMemS_congrP NDP.hyp0 (.eqRefl c))
          (exCongr_free_P (by hfpx [collRP_hasFree hθ]) (Hull.andCongrG (NDP.iffRefl _)
            (cRc_P hθ u₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)
              (.eqRefl w) NDP.hyp0)))))
        (by hfpx [hColl_w_y_yv]) (NDP.andER NDP.hyp1)
    refine NDP.exE_free (by hfpx [hHgen_w, hθ.free]) (by hfpx [hθ.free]) (.impE h2 NDP.hyp0) ?_
    refine NDP.exE_free (by hfpx [hHgen_u0, hColl_w_y_u0, hθ.free]) (by hfpx [hθ.free])
      (NDP.andER NDP.hyp0) ?_
    exact exI_via_eq_P (x := u) (y := u₀)
      (.impI (Hull.andCongrG (foMemS_congrP NDP.hyp0 (.eqRefl A))
        (rcg_P hθ (by omega) (by omega) (by omega) (by omega) NDP.hyp0 (.eqRefl y))))
      (by hfpx [hθ.free]) (NDP.andI (foMemS_intro_P (NDP.andEL NDP.hyp0) (NDP.andEL NDP.hyp1))
        (NDP.andER NDP.hyp0))
  exact exI_via_eq_P (x := Bv) (y := c)
    (.impI (Hull.andCongrG
      (allCongr_free_P (by hfpx [hθ.free]) (NDP.impCongr (NDP.iffRefl _)
        (exCongr_free_P (by hfpx [hθ.free]) (Hull.andCongrG (foMemS_congrP (.eqRefl y) NDP.hyp0)
          (NDP.iffRefl _)))))
      (allCongr_free_P (by hfpx [hθ.free]) (NDP.impCongr (foMemS_congrP (.eqRefl y) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by hfpx [hθ.free]) (NDP.andI hC1 hC2)

@[no_expose] def kit_coll_P (Γ : List FOFormulaP) (θ : ℕ → ℕ →
    FOFormulaP) (K Bv A u y : ℕ) (hθ : Fam2P θ K)
    (hBK : K ≤ Bv) (huK : K ≤ u) (hyK : K ≤ y) (hBu : Bv ≠ u) (hBy : Bv ≠ y) (huy : u ≠ y)
    (hAB : A ≠ Bv) (hAu : A ≠ u) (hAy : A ≠ y) :
    NDP AxPRaw Γ (.imp (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (θ u y))))
      (.ex Bv (.and (.all u (.imp (toFormulaP (foMemS u A)) (.ex y (.and (toFormulaP (foMemS y Bv))
        (θ u y)))))
        (.all y (.imp (toFormulaP (foMemS y Bv)) (.ex u (.and (toFormulaP (foMemS u A))
          (θ u y)))))))) :=
  let B := max (max K A) (max Bv (max u y)) + 1
  kit_coll_P_aux Γ θ K Bv A u y B hθ hBK huK hyK hBu hBy huy hAB hAu hAy
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 4c. `kit_sep_P` -/

def sepPhiP (ψ : ℕ → FOFormulaP) (A e z₀ t q : ℕ) : FOFormulaP :=
  .or (.and (.eq t A) (.eq q e))
    (.and (.mem t A) (.and (toFormulaP (foSingM q t)) (.ex z₀ (.and (toFormulaP (foSingM t z₀))
      (ψ z₀)))))

private theorem sepPhiP_onlyPred0 (ψ : ℕ → FOFormulaP) (hψ0 : ∀ a, (ψ a).onlyPred0 = true)
    (A e z₀ t q : ℕ) : (sepPhiP ψ A e z₀ t q).onlyPred0 = true := by
  simp [sepPhiP, FOFormulaP.onlyPred0, hψ0]

private theorem sepPhiP_hasFree {ψ : ℕ → FOFormulaP} {K : ℕ} (hψ : Fam1P ψ K)
    {A e z₀ t q v : ℕ} (hvt : v ≠ t) (hvA : v ≠ A) (hvq : v ≠ q) (hve : v ≠ e)
    (hvK : K ≤ v) (hz₀K : K ≤ z₀) :
    (sepPhiP ψ A e z₀ t q).hasFree v = false := by
  by_cases hvz : v = z₀
  · subst hvz; hfpx [sepPhiP]
  · hfpx [sepPhiP, hψ.free]

private def sepPhiP_congr_t {ψ : ℕ →
    FOFormulaP} (A e z₀ : ℕ) {t₁ t₂ q : ℕ} (h1 : t₁ ≠ z₀) (h2 : t₂ ≠ z₀) :
    NDP AxPRaw [] (.imp (.eq t₁ t₂) (.iff (sepPhiP ψ A e z₀ t₁ q) (sepPhiP ψ A e z₀ t₂ q))) :=
  .impI (Hull.orCongrG (Hull.andCongrG (eqCongrIff_P NDP.hyp0 (.eqRefl A)) (NDP.iffRefl _))
    (Hull.andCongrG (memCongrIff_P NDP.hyp0 (.eqRefl A)) (Hull.andCongrG (foSingM_congrP (.eqRefl q) NDP.hyp0)
      (exCongr_free_P (by hfp0) (Hull.andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl z₀))
        (NDP.iffRefl _))))))

private def sepPhiP_congr_q (ψ : ℕ → FOFormulaP) (A e z₀ : ℕ) {t q₁ q₂ : ℕ} :
    NDP AxPRaw [] (.imp (.eq q₁ q₂) (.iff (sepPhiP ψ A e z₀ t q₁) (sepPhiP ψ A e z₀ t q₂))) :=
  .impI (Hull.orCongrG (Hull.andCongrG (NDP.iffRefl _) (eqCongrIff_P NDP.hyp0 (.eqRefl e)))
    (Hull.andCongrG (NDP.iffRefl _) (Hull.andCongrG (foSingM_congrP NDP.hyp0 (.eqRefl t)) (NDP.iffRefl _))))

private def sep_final_P {Γ : List FOFormulaP} (ψ : ℕ →
    FOFormulaP) (K B A z u X : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (hzK : K ≤ z) (hBz : B ≠ z) (hBu : B ≠ u) (hAB : A ≠ B) (hXB : X ≠ B) (hXz : X ≠
      z) (hXu : X ≠ u)
    (hb : NDP AxPRaw Γ (.and (.all u (.imp (.mem u X) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z X)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :=
  exI_via_eq_P (x := B) (y := X)
    (.impI (Hull.andCongrG (allCongr_free_P (by hfpa []) (NDP.impCongr (memCongrIff_P
      (.eqRefl u) NDP.hyp0)
        (NDP.iffRefl _)))
      (allCongr_free_P (by hfpa [hψ.free]) (Hull.iffCongrG (foMemS_congrP (.eqRefl z) NDP.hyp0)
        (NDP.iffRefl _)))))
    (by hfpa [hψ.free]) hb

private def kit_sep_P_aux (Γ : List FOFormulaP) (ψ : ℕ →
    FOFormulaP) (K B A z u Bb c : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (_hzK : K ≤ z) (_huK : K ≤ u) (hBz : B ≠ z) (hBu : B ≠ u) (_hzu : z ≠
      u) (hAB : A ≠ B)
    (hAz : A ≠ z) (hAu : A ≠ u)
    (hBb_K : K ≤ Bb) (hBb_A : A < Bb) (hBb_B : B < Bb) (hBb_z : z < Bb) (hBb_u : u < Bb)
    (hcB : Bb + 8 < c) (hcFr : (sepPhiP ψ A Bb (Bb + 5) (Bb + 3) (Bb + 4)).freshVar ≤ c) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) := by
  let e := Bb
  let w₀ := Bb + 1
  let z₁ := Bb + 2
  let d := Bb + 3
  let h := Bb + 4
  let z₀ := Bb + 5
  let ww := Bb + 6
  let p := Bb + 7
  apply NDP.weakenNil
  refine NDP.byCases (φ := .ex w₀ (toFormulaP (foSingM A w₀))) ?_ ?_
  · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) NDP.hyp0 ?_
    refine NDP.byCases (φ := .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))) ?_ ?_
    · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) NDP.hyp0 ?_
      refine sep_final_P ψ K B A z u A hψ hBK _hzK hBz hBu hAB hAB hAz hAu
        (NDP.andI (NDP.allI_free (by hfpx [hψ.free]) (.impI (NDP.orIL NDP.hyp0)))
          (NDP.allI_free (by hfpx [hψ.free]) (NDP.iffI (.impI (NDP.andI NDP.hyp0 ?_))
            (.impI (NDP.andEL NDP.hyp0)))))
      refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega)
        (by omega) NDP.hyp0 ?_
      have hww : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A), toFormulaP (foMemS z A),
          .and (toFormulaP (foSingM w₀ z₁)) (ψ z₁),
          .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁)), toFormulaP (foSingM A w₀),
          .ex w₀ (toFormulaP (foSingM A w₀))] (.eq ww w₀) :=
        foSingM_eq_of_mem_P hyp4P (NDP.andER NDP.hyp0)
      have hzz₁ : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A), toFormulaP (foMemS z A),
          .and (toFormulaP (foSingM w₀ z₁)) (ψ z₁),
          .ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁)), toFormulaP (foSingM A w₀),
          .ex w₀ (toFormulaP (foSingM A w₀))] (.eq z z₁) :=
        foSingM_eq_of_mem_P (NDP.andEL NDP.hyp2) (NDP.eqMemRE hww (foSingM_mem_self_P
          (NDP.andEL NDP.hyp0)))
      exact .impE (NDP.iffER (psc_P hψ (by omega) (by omega) hzz₁)) (NDP.andER NDP.hyp2)
    · refine NDP.exE_free (by hfpx [hψ.free]) (by hfpx [hψ.free]) (nd_empty_ex_P e) ?_
      refine sep_final_P ψ K B A z u e hψ hBK _hzK hBz hBu hAB (by omega) (by omega) (by omega)
        (NDP.andI (NDP.allI_free (by hfpx [hψ.free])
          (.impI (NDP.efqE (foEmpty_elim_P NDP.hyp1 NDP.hyp0))))
          (NDP.allI_free (by hfpx [hψ.free]) (NDP.iffI (.impI ?_) (.impI ?_))))
      · refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega)
          (by omega) NDP.hyp0 ?_
        exact NDP.efqE (foEmpty_elim_P NDP.hyp2 (NDP.andER NDP.hyp0))
      · refine foMemS_elim_P (w := ww) (by hfpx [hψ.free]) (by hfpx [hψ.free]) (by omega) (by omega)
          (NDP.andEL NDP.hyp0) ?_
        have hww : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z),
            toFormulaP (foEmpty e),
            .not (.ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))), toFormulaP (foSingM A w₀),
            .ex w₀ (toFormulaP (foSingM A w₀))] (.eq ww w₀) :=
          foSingM_eq_of_mem_P hyp4P (NDP.andER NDP.hyp0)
        have hw₀z : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z),
            toFormulaP (foEmpty e),
            .not (.ex z₁ (.and (toFormulaP (foSingM w₀ z₁)) (ψ z₁))), toFormulaP (foSingM A w₀),
            .ex w₀ (toFormulaP (foSingM A w₀))] (toFormulaP (foSingM w₀ z)) :=
          .impE (NDP.iffEL (foSingM_congrP hww (.eqRefl z))) (NDP.andEL NDP.hyp0)
        exact NDP.efqE (NDP.notE NDP.hyp3 (exI_via_eq_P (x := z₁) (y := z)
          (.impI (Hull.andCongrG (foSingM_congrP (.eqRefl w₀) NDP.hyp0) (psc_P hψ (by omega)
            (by omega) NDP.hyp0)))
          (by hfpx [hψ.free]) (NDP.andI hw₀z (NDP.andER NDP.hyp1))))
  · refine NDP.exE_free (by hfp0) (by hfpx [hψ.free]) (nd_empty_ex_P e) ?_
    have hhull : NDP AxPRaw [toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))]
        (.ex c (.and (foHullPP (sepPhiP ψ A e z₀ d h) c d h)
          (foHullBP (sepPhiP ψ A e z₀ d e) c d))) :=
      hull_seed_P _ _ c d h e (sepPhiP_onlyPred0 ψ hψ.pred0 _ _ _ _ _)
        (FOFormulaP.predLenOK_always _)
        (FOFormulaP.usesVar_of_ge_freshVar _ hcFr) (sepPhiP_congr_q ψ A e z₀)
        (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    let Hsep : FOFormulaP :=
      .and (foHullPP (sepPhiP ψ A e z₀ d h) c d h) (foHullBP (sepPhiP ψ A e z₀ d e) c d)
    have hHsep_free : ∀ {v : ℕ}, K ≤ v → v ≠ d → v ≠ A → v ≠ h → v ≠ e → v ≠ c →
        (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree v = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree v = false := by
      intro v hvK hvd hvA hvh hve hvc
      have h1 : (sepPhiP ψ A e z₀ d h).hasFree v = false :=
        sepPhiP_hasFree hψ hvd hvA hvh hve hvK (by omega)
      have h2 : (sepPhiP ψ A e z₀ d e).hasFree v = false :=
        sepPhiP_hasFree hψ hvd hvA hve hve hvK (by omega)
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not,
        FOFormulaP.natEq_false_of_ne' hvd, FOFormulaP.natEq_false_of_ne' hvh,
        FOFormulaP.natEq_false_of_ne' hvc, h1, h2]
    have hHsep_d : (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree d = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree d = false := by
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not, natEq_self,
        FOFormulaP.natEq_false_of_ne' (show d ≠ h by omega),
        FOFormulaP.natEq_false_of_ne' (show d ≠ c by omega)]
    have hHsep_h : (foHullPP (sepPhiP ψ A e z₀ d h) c d h).hasFree h = false ∧
        (foHullBP (sepPhiP ψ A e z₀ d e) c d).hasFree h = false := by
      have h2 : (sepPhiP ψ A e z₀ d e).hasFree h = false :=
        sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      constructor <;> simp [FOFormulaP.hasFree,
        foHullPP, foHullSP, foHullBP, foSubP, FOFormulaP.not, natEq_self,
        FOFormulaP.natEq_false_of_ne' (show h ≠ d by omega),
        FOFormulaP.natEq_false_of_ne' (show h ≠ c by omega), h2]
    have hHsep_u := hHsep_free (v := u) _huK (by omega) hAu.symm (by omega) (by omega) (by omega)
    have hHsep_z := hHsep_free (v := z) _hzK (by omega) hAz.symm (by omega) (by omega) (by omega)
    have hHsep_ww :=
      hHsep_free (v := ww) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hHsep_z0 :=
      hHsep_free (v := z₀) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hHsep_p :=
      hHsep_free (v := p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_u_e_h : (sepPhiP ψ A e z₀ u e).hasFree h = false :=
      sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_ww_e_h : (sepPhiP ψ A e z₀ ww e).hasFree h = false :=
      sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hSep_ww_h_z0 : (sepPhiP ψ A e z₀ ww h).hasFree z₀ = false := by
      simp [sepPhiP, FOFormulaP.hasFree, FOFormulaP.or, FOFormulaP.and, FOFormulaP.ex,
        FOFormulaP.not,
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ ww by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ A by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ h by omega),
        FOFormulaP.natEq_false_of_ne' (show z₀ ≠ e by omega),
        toFormulaP_hasFree, hasFree_foSingM, natEq_self]
    refine NDP.exE_free (by hfpa []) (by hfpa [hψ.free]) hhull ?_
    have hAc : NDP AxPRaw [Hsep,
        toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.mem A c) := by
      have hex : NDP AxPRaw [Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex d (sepPhiP ψ A e z₀ d e)) :=
        exI_via_eq_P (x := d) (y := A) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (NDP.orIL (NDP.andI (.eqRefl A) (.eqRefl e)))
      refine NDP.exE_free (by hfpa [Hsep, hHsep_d.1, hHsep_d.2]) (by hfpa []) (hullB_elim_P
        (NDP.andER NDP.hyp0) hex) ?_
      exact NDP.orE (NDP.andEL NDP.hyp0) (NDP.eqMemLE (NDP.andEL NDP.hyp0) (NDP.andER NDP.hyp1))
        (NDP.efqE (foEmpty_elim_P NDP.hyp3 (foSingM_mem_self_P (NDP.andEL (NDP.andER NDP.hyp0)))))
    refine sep_final_P ψ K B A z u c hψ hBK _hzK hBz hBu hAB (by omega) (by omega) (by omega)
      (NDP.andI (NDP.allI_free (by hfpa [Hsep, hHsep_u.1, hHsep_u.2]) (.impI ?_))
        (NDP.allI_free (by hfpa [Hsep, hHsep_z.1, hHsep_z.2, hψ.free]) (NDP.iffI (.impI ?_)
          (.impI ?_))))
    · have hex : NDP AxPRaw [.mem u c, Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex h (sepPhiP ψ A e z₀ u h)) :=
        hullP_upper'_P _ _ (u := u) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (NDP.andEL NDP.hyp1) NDP.hyp0
      refine NDP.exE_free (by hfpa [Hsep, hHsep_h.1, hHsep_h.2, hSep_u_e_h]) (by hfpa []) hex ?_
      exact NDP.orE NDP.hyp0 (NDP.orIR (NDP.andEL NDP.hyp0)) (NDP.orIL (NDP.andEL NDP.hyp0))
    · refine foMemS_elim_P (w := ww) (by hfpa [Hsep, hHsep_ww.1, hHsep_ww.2]) (by hfpa [hψ.free])
        (by omega) (by omega) NDP.hyp0 ?_
      have hex : NDP AxPRaw [.and (toFormulaP (foSingM ww z)) (.mem ww c), toFormulaP (foMemS z c),
          Hsep, toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex h (sepPhiP ψ A e z₀ ww h)) :=
        hullP_upper'_P _ _ (u := ww) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (NDP.andEL NDP.hyp2) (NDP.andER NDP.hyp0)
      refine NDP.exE_free (by hfpa [Hsep, hHsep_h.1, hHsep_h.2, hSep_ww_e_h])
        (by hfpa [hψ.free]) hex ?_
      refine NDP.orE NDP.hyp0 ?_ ?_
      · have hAz : NDP AxPRaw [.and (.eq ww A) (.eq h e), sepPhiP ψ A e z₀ ww h,
            .and (toFormulaP (foSingM ww z)) (.mem ww c), toFormulaP (foMemS z c),
            Hsep, toFormulaP (foEmpty e),
              .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (toFormulaP (foSingM A z)) :=
          .impE (NDP.iffEL (foSingM_congrP (NDP.andEL NDP.hyp0) (.eqRefl z))) (NDP.andEL NDP.hyp2)
        exact NDP.efqE (NDP.notE (NDP.hyp (by simp)) (exI_via_eq_P (x := w₀) (y := z)
          (.impI (foSingM_congrP (.eqRefl A) NDP.hyp0)) (by hfpa []) hAz))
      · refine NDP.exE_free (by hfpa [Hsep, hHsep_z0.1, hHsep_z0.2, hSep_ww_h_z0])
          (by hfpa [hψ.free]) (NDP.andER (NDP.andER NDP.hyp0)) ?_
        have hzz₀ : NDP AxPRaw [.and (toFormulaP (foSingM ww z₀)) (ψ z₀),
            .and (.mem ww A) (.and (toFormulaP (foSingM h ww))
              (.ex z₀ (.and (toFormulaP (foSingM ww z₀)) (ψ z₀)))),
            sepPhiP ψ A e z₀ ww h, .and (toFormulaP (foSingM ww z)) (.mem ww c),
              toFormulaP (foMemS z c),
            Hsep, toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.eq z z₀) :=
          foSingM_eq_of_mem_P (NDP.andEL NDP.hyp0) (foSingM_mem_self_P (NDP.andEL NDP.hyp3))
        exact NDP.andI (foMemS_intro_P (NDP.andEL NDP.hyp3) (NDP.andEL NDP.hyp1))
          (.impE (NDP.iffER (psc_P hψ (by omega) (by omega) hzz₀)) (NDP.andER NDP.hyp0))
    · refine foMemS_elim_P (w := ww) (by hfpa [Hsep, hHsep_ww.1, hHsep_ww.2, hψ.free])
        (by hfpa [hψ.free]) (by omega) (by omega) (NDP.andEL NDP.hyp0) ?_
      refine NDP.exE_free (by hfpa [Hsep, hHsep_p.1, hHsep_p.2, hψ.free]) (by hfpa [hψ.free])
        (nd_sing_ex_P (w := p) (x := ww) (by omega)) ?_
      have hBp : NDP AxPRaw [toFormulaP (foSingM p ww),
        .and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (foHullBP (sepPhiP ψ A e z₀ d p) c d) :=
        hullP_hullB'_P _ _ (u := A) (sepPhiP_congr_q ψ A e z₀)
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (NDP.andEL NDP.hyp3) (NDP.weaken1 (NDP.weaken1 (NDP.weaken1 hAc)))
          (foSubM_of_sing_P NDP.hyp0 (NDP.andER NDP.hyp1))
      have hex : NDP AxPRaw [toFormulaP (foSingM p ww),
        .and (toFormulaP (foSingM ww z)) (.mem ww A),
          .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
          toFormulaP (foEmpty e),
            .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.ex d (sepPhiP ψ A e z₀ d p)) :=
        exI_via_eq_P (x := d) (y := ww) (sepPhiP_congr_t A e z₀ (by omega) (by omega))
          (sepPhiP_hasFree hψ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (NDP.orIR (NDP.andI (NDP.andER NDP.hyp1) (NDP.andI NDP.hyp0
            (exI_via_eq_P (x := z₀) (y := z)
              (.impI (Hull.andCongrG (foSingM_congrP (.eqRefl ww) NDP.hyp0) (psc_P hψ (by omega)
                (by omega) NDP.hyp0)))
              (by hfpa [hψ.free]) (NDP.andI (NDP.andEL NDP.hyp1) (NDP.andER NDP.hyp2))))))
      refine NDP.exE_free (by hfpa [Hsep, hHsep_d.1, hHsep_d.2, hψ.free]) (by hfpa [hψ.free])
        (hullB_elim_P hBp hex) ?_
      refine NDP.orE (NDP.andEL NDP.hyp0) ?_ ?_
      · exact NDP.efqE (foEmpty_elim_P (NDP.hyp (by simp)) (NDP.eqMemRE (NDP.andER NDP.hyp0)
          (foSingM_mem_self_P NDP.hyp2)))
      · have hdww :
          NDP AxPRaw [.and (.mem d A) (.and (toFormulaP (foSingM p d))
          (.ex z₀ (.and (toFormulaP (foSingM d z₀)) (ψ z₀)))),
            .and (sepPhiP ψ A e z₀ d p) (.mem d c), toFormulaP (foSingM p ww),
            .and (toFormulaP (foSingM ww z)) (.mem ww A),
            .and (toFormulaP (foMemS z A)) (ψ z), Hsep,
            toFormulaP (foEmpty e), .not (.ex w₀ (toFormulaP (foSingM A w₀)))] (.eq d ww) :=
          foSingM_eq_of_mem_P NDP.hyp2 (foSingM_mem_self_P (NDP.andEL (NDP.andER NDP.hyp0)))
        exact foMemS_intro_P (NDP.andEL NDP.hyp3) (NDP.eqMemLE hdww (NDP.andER NDP.hyp1))

@[no_expose] def kit_sep_P (Γ : List FOFormulaP) (ψ : ℕ → FOFormulaP) (K B A z u : ℕ) (hψ : Fam1P ψ K)
    (hBK : K ≤ B) (hzK : K ≤ z) (huK : K ≤ u) (hBz : B ≠ z) (hBu : B ≠ u) (hzu : z ≠ u) (hAB : A ≠
      B)
    (hAz : A ≠ z) (hAu : A ≠ u) :
    NDP AxPRaw Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (toFormulaP (foMemS z B)) (.and (toFormulaP (foMemS z A)) (ψ z)))))) :=
  let Bb := max (max K A) (max B (max z u)) + 1
  let c := max (Bb + 8) (sepPhiP ψ A Bb (Bb + 5) (Bb + 3) (Bb + 4)).freshVar + 1
  kit_sep_P_aux Γ ψ K B A z u Bb c hψ hBK hzK huK hBz hBu hzu hAB hAz hAu
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end SGenCollSepP

end RepP

end OpenTuring.Theory.ZF.ORear.Internal
