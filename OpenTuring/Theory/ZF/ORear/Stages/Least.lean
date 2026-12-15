module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.Stages.Successor
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.StageLeast

/-!
# Least stages (Scott's trick) (`OpenTuring.Theory.ZF.ORear.Stages.Least`)

For a formula `θ(s)`: if some stage satisfies `θ`, there is a least one (`ls_exists`); least
stages are unique (`ls_unique`); hence Replacement collects `{least θ(p,·)-stage : p ∈ X}`
(`ls_coll`).
-/


@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear


namespace ZFStages

open Internal.Hull

theorem usesVar_subst_self' {x y : Nat} {φ : FOFormula} (hxy : x ≠ y)
    (h : φ.hasBound x = false) : (φ.subst x y).usesVar x = false :=
  FOFormula.usesVar_subst_self hxy φ h

theorem subst_noop' {x y : Nat} {φ : FOFormula} (h : φ.usesVar x = false) : φ.subst x y = φ :=
  FOFormula.subst_noop φ h

/-- `a` is a least stage satisfying `θ(s)` (binder `t` for the minimality clause). -/
abbrev lsAt (K : Nat) (θ : FOFormula) (s t a : Nat) : FOFormula :=
  .and (fStg K a) (.and (θ.subst s a)
    (.all t (.imp (fStg K t) (.imp (.mem t a) (.not (θ.subst s t))))))

/-- Discharger: arithmetic, hypotheses, and `usesVar`/`hasBound` through substitutions. -/
scoped syntax "fo_disch" : tactic
scoped macro_rules
  | `(tactic| fo_disch) => `(tactic| first
      | omega
      | assumption
      | (apply usesVar_subst_ne' <;> fo_disch)
      | (apply usesVar_subst_self' <;> fo_disch)
      | (rw [FOFormula.hasBound_subst]; fo_disch))

/-- Extended side-condition solver: also uses all local hypotheses (tried first). -/
scoped macro_rules
  | `(tactic| fo_simp) => `(tactic| ((simp (disch := fo_disch) only [
      lsAt, FOFormula.subst_self, subst_noop', usesVar_subst_self', ↓reduceIte,
      FOFormula.subst, FOFormula.usesVar, FOFormula.hasBound, freshIn, natEq_false_of_ne,
      natEq_self, ite_eq_left, ite_eq_right, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.not_true,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_true, Bool.true_or,
      Bool.or_self, subst_fSub, subst_fRegOn, subst_fIsHier, subst_fWF, subst_fStg,
      usesVar_fSub, usesVar_fRegOn, usesVar_fIsHier, usesVar_fWF, usesVar_fStg,
      hasBound_fSub, hasBound_fRegOn, hasBound_fIsHier, hasBound_fWF, hasBound_fStg,
      FOFormula.hasBound_subst, usesVar_subst_ne', subst_subst_same, subst_subst_fresh, *])
      <;> try rfl))

theorem ls_exists_core (kB : BasicSetsKit) (K M s t s₀ : Nat) (θ : FOFormula)
    (hs : K + 5 ≤ s) (ht : K + 5 ≤ t) (hs₀ : K + 5 ≤ s₀) (hM : K + 5 ≤ M) (hsM : s < M)
    (htM : t < M) (hs₀M : s₀ < M) (hst : s ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθs₀ : θ.hasBound s₀ = false)
    (hθt : θ.usesVar t = false) :
    ND ZFAx [] (.imp (fStg K s₀) (.imp (θ.subst s s₀) (.ex s (lsAt K θ s t s)))) := by
  apply NDP.retract
  have d := ZFStagesP.ls_exists_core (liftBasicSetsKit kB) K M s t s₀ (toFormulaP θ)
    hs ht hs₀ hM hsM htM hs₀M hst (by simpa using hθM) (by simpa using hθs)
    (by simpa using hθs₀) (by simpa using hθt)
  simp only [ZFStagesP.lsAt, toFormulaP_subst] at d
  exact d

theorem ls_exists (kB : BasicSetsKit) (K s t s₀ : Nat) (θ θs₀ : FOFormula) {Γ : List FOFormula}
    (d1 : ND ZFAx Γ (fStg K s₀)) (d2 : ND ZFAx Γ θs₀)
    (hθs : θ.hasBound s = false := by fo_simp) (hθs₀ : θ.hasBound s₀ = false := by fo_simp)
    (hθt : θ.usesVar t = false := by fo_simp) (heq : θ.subst s s₀ = θs₀ := by fo_simp)
    (hs : K + 5 ≤ s := by omega) (ht : K + 5 ≤ t := by omega) (hs₀ : K + 5 ≤ s₀ := by omega)
    (hst : s ≠ t := by omega) :
    ND ZFAx Γ (.ex s (lsAt K θ s t s)) :=
  app2 (ls_exists_core kB K (K + 5 + s + t + s₀ + θ.freshVar) s t s₀ θ hs ht hs₀ (by omega)
    (by omega) (by omega) (by omega) hst (by omega) hθs hθs₀ hθt) d1 (by rw [heq]; exact d2)

theorem ls_unique_core (kB : BasicSetsKit) (K s t a b : Nat) (θ : FOFormula)
    (ha : K + 5 ≤ a) (hb : K + 5 ≤ b) (ht : K + 5 ≤ t) (hat : a ≠ t) (hbt : b ≠ t)
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false) :
    ND ZFAx [] (.imp (lsAt K θ s t a) (.imp (lsAt K θ s t b) (.eq a b))) := by
  apply NDP.retract
  have d := ZFStagesP.ls_unique_core (liftBasicSetsKit kB) K s t a b (toFormulaP θ)
    ha hb ht hat hbt (by simpa using hθt) (by simpa using hθa) (by simpa using hθb)
  simp only [ZFStagesP.lsAt, toFormulaP_subst] at d
  exact d

theorem ls_unique (kB : BasicSetsKit) (K s t a b : Nat) (θ : FOFormula) {Γ : List FOFormula}
    (da : ND ZFAx Γ (lsAt K θ s t a)) (db : ND ZFAx Γ (lsAt K θ s t b))
    (hθt : θ.usesVar t = false) (hθa : θ.hasBound a = false) (hθb : θ.hasBound b = false)
    (ha : K + 5 ≤ a := by omega) (hb : K + 5 ≤ b := by omega) (ht : K + 5 ≤ t := by omega)
    (hat : a ≠ t := by omega) (hbt : b ≠ t := by omega) :
    ND ZFAx Γ (.eq a b) :=
  app2 (ls_unique_core kB K s t a b θ ha hb ht hat hbt hθt hθa hθb) da db

/-- Collection of least stages: `∃ b, ∀ s, s ∈ b ↔ ∃ p ∈ X, s is a least θ(p, ·)-stage`. -/
theorem ls_coll_core (kB : BasicSetsKit) (K M X Bv p s t : Nat) (θ : FOFormula)
    (_hX : X < K ∨ K + 5 ≤ X) (hBv : K + 5 ≤ Bv) (hp : p < K ∨ K + 5 ≤ p) (hs : K + 5 ≤ s)
    (ht : K + 5 ≤ t) (hM : K + 5 ≤ M) (hXM : X < M) (hBvM : Bv < M) (hpM : p < M) (hsM : s <
      M) (htM : t < M)
    (hXBv : X ≠ Bv) (hXp : X ≠ p) (hXs : X ≠ s) (hBvp : Bv ≠ p) (hBvs : Bv ≠ s) (hps : p ≠ s)
    (hst : s ≠ t) (hpt : p ≠ t) (hBvt : Bv ≠ t)
    (hθM : θ.freshVar ≤ M) (hθs : θ.hasBound s = false) (hθp : θ.hasBound p = false)
    (hθt : θ.usesVar t = false) (hθBv : θ.usesVar Bv = false) :
    ND ZFAx [] (.ex Bv (.all s (.iff (.mem s Bv) (.ex p (.and (.mem p X) (lsAt K θ s t s)))))) := by
  apply NDP.retract
  have d := ZFStagesP.ls_coll_core (liftBasicSetsKit kB) K M X Bv p s t (toFormulaP θ)
    _hX hBv hp hs ht hM hXM hBvM hpM hsM htM hXBv hXp hXs hBvp hBvs hps hst hpt hBvt
    (by simpa using hθM) (by simpa using hθs) (by simpa using hθp)
    (by simpa using hθt) (by simpa using hθBv)
  simp only [ZFStagesP.lsAt, toFormulaP_subst] at d
  exact d

end ZFStages

end OpenTuring.Theory.ZF.ORear
