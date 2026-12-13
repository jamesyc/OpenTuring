/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Numerals
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ProofTransform

/-! Simultaneous substitution for two distinguished slots. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM

section Helpers

variable {M : Type} [PAStructure M] [PAModel M]

private theorem one_sub_one_pam : (1 : PAM M) - 1 = 0 := by
  simpa only [zero_add] using add_sub_cancel_right_pam (0 : PAM M) 1

private theorem sub_one_eq_zero_iff {x : PAM M} (hx : x ≠ 0) : x - 1 = 0 ↔ x = 1 := by
  rcases eq_zero_or_exists_succ x with rfl | ⟨r, rfl⟩
  · exact absurd rfl hx
  · rw [add_sub_cancel_right_pam]
    constructor
    · intro hr; rw [hr, zero_add]
    · intro hr; exact (add_left_inj_pam 1).mp (by rw [add_comm 1 r, hr, add_comm 1 0, zero_add])

@[simp] theorem fListGetA_cons_zero (a tl : PAM M) :
    fListGetA (fConsA a tl) 0 = a := by
  simp only [fListGetA_cons, ite_true]

@[simp] theorem fListGetA_cons_one (a tl : PAM M) :
    fListGetA (fConsA a tl) 1 = fListGetA tl 0 := by
  simp only [fListGetA_cons, ite_eq_right one_ne_zero_pam, one_sub_one_pam]

theorem fListGetA_fListSetA_zero_of_ne {xs y : PAM M} (hxs : xs ≠ 0) :
    fListGetA (fListSetA xs 0 y) 0 = y ∧ fListGetA (fListSetA xs 0 y) 1 = fListGetA xs 1 := by
  rw [fConsA_eta hxs, fListSetA_cons, ite_eq_left rfl]
  exact ⟨fListGetA_cons_zero _ _, by rw [fListGetA_cons_one, fListGetA_cons_one]⟩

theorem fListGetA_fListSetA_one_of_ne {xs y : PAM M} (h1 : 1 < fListLenA xs) :
    fListGetA (fListSetA xs 1 y) 0 = fListGetA xs 0 ∧ fListGetA (fListSetA xs 1 y) 1 = y := by
  have hxs : xs ≠ 0 := by
    intro hz; subst hz; rw [fListLenA_zero] at h1; exact not_lt_zero_pam 1 h1
  rw [fConsA_eta hxs] at h1 ⊢
  rw [fListLenA_cons] at h1
  have htl : fListTailA xs ≠ 0 := by
    intro hz
    rw [hz, fListLenA_zero, zero_add] at h1
    exact lt_irrefl (1 : PAM M) h1
  rw [fConsA_eta htl, fListSetA_cons, ite_eq_right one_ne_zero_pam, one_sub_one_pam,
    fListSetA_cons, ite_eq_left rfl]
  exact ⟨by rw [fListGetA_cons_zero, fListGetA_cons_zero],
    by rw [fListGetA_cons_one, fListGetA_cons_zero]⟩

theorem fListGetA_fListSetA_ge_two {xs idx y : PAM M} (h0 : idx ≠ 0) (h1 : idx ≠ 1) :
    fListGetA (fListSetA xs idx y) 0 = fListGetA xs 0 ∧
    fListGetA (fListSetA xs idx y) 1 = fListGetA xs 1 := by
  by_cases hxs : xs = 0
  · subst hxs; simp only [fListSetA_zero, true_and]
  · rw [fConsA_eta hxs, fListSetA_cons, ite_eq_right h0]
    refine ⟨by rw [fListGetA_cons_zero, fListGetA_cons_zero], ?_⟩
    rw [fListGetA_cons_one, fListGetA_cons_one]
    by_cases htl : fListTailA xs = 0
    · rw [htl, fListSetA_zero]
    · have him1 : idx - 1 ≠ 0 := fun hz ↦ h1 ((sub_one_eq_zero_iff h0).mp hz)
      rw [fConsA_eta htl, fListSetA_cons, ite_eq_right him1, fListGetA_cons_zero,
        fListGetA_cons_zero]

theorem fListHasA_eq_zero_of_ne_pair {v xs : PAM M} (hlen : fListLenA xs ≤ 2)
    (hv0 : v ≠ fListGetA xs 0) (hv1 : v ≠ fListGetA xs 1) : fListHasA v xs = 0 := by
  by_cases h0 : xs = 0
  · subst h0; exact fListHasA_zero v
  · rw [fConsA_eta h0] at hlen hv0 hv1 ⊢
    rw [fListGetA_cons_zero] at hv0
    rw [fListGetA_cons_one] at hv1
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff]
    refine ⟨hv0, ?_⟩
    by_cases htl : fListTailA xs = 0
    · rw [htl]; exact fListHasA_zero v
    · rw [fConsA_eta htl] at hlen hv1 ⊢
      rw [fListGetA_cons_zero] at hv1
      rw [fListLenA_cons, fListLenA_cons] at hlen
      have h2 : fListLenA (fListTailA (fListTailA xs)) + 2 ≤ 2 := by
        simpa only [add_assoc, show (1 : PAM M) + 1 = 2 by ring] using hlen
      have hnil : fListTailA (fListTailA xs) = 0 := by
        by_contra hne
        rw [fConsA_eta hne, fListLenA_cons, add_assoc] at h2
        have h3 : (2 : PAM M) < fListLenA (fListTailA (fListTailA (fListTailA xs))) + (1 + 2) := by
          refine lt_of_lt_of_le (lt_succ_self_pam 2) ?_
          have : (2 : PAM M) + 1 = 0 + (1 + 2) := by ring
          rw [this]
          exact add_le_add_pam (zero_le_pam _) le_rfl
        exact not_lt_of_ge h2 h3
      rw [hnil, fListHasA_cons, fListHasA_zero, bOrA_zero_iff, bEqA_zero_iff]
      exact ⟨hv1, rfl⟩

theorem fListGetA_fListSubstA {xs idx u v : PAM M} (hidx : idx < fListLenA xs) :
    fListGetA (fListSubstA u v xs) idx = if fListGetA xs idx = u then v else fListGetA xs idx := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ idx₀ u₀ v₀ : PAM M,
      idx₀ < fListLenA xs₀ →
      fListGetA (fListSubstA u₀ v₀ xs₀) idx₀ =
        if fListGetA xs₀ idx₀ = u₀ then v₀ else fListGetA xs₀ idx₀) := by
    have hbody : PADefN 4 (fun zs : Fin 4 → PAM M ↦
        zs 1 < fListLenA (zs 0) →
        (fListGetA (zs 0) (zs 1) = zs 2 ∧
          fListGetA (fListSubstA (zs 2) (zs 3) (zs 0)) (zs 1) = zs 3) ∨
        (fListGetA (zs 0) (zs 1) ≠ zs 2 ∧
          fListGetA (fListSubstA (zs 2) (zs 3) (zs 0)) (zs 1) = fListGetA (zs 0) (zs 1))) :=
      paDef_imp (paDef_lt (paFun_proj 1) (paFun_fListLenA (paFun_proj 0)))
        (paDef_or
          (paDef_and (paDef_eq (paFun_fListGetA (paFun_proj 0) (paFun_proj 1)) (paFun_proj 2))
            (paDef_eq (paFun_fListGetA (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
              (paFun_proj 0))
              (paFun_proj 1)) (paFun_proj 3)))
          (paDef_and (paDef_not (paDef_eq (paFun_fListGetA (paFun_proj 0) (paFun_proj 1))
            (paFun_proj 2)))
            (paDef_eq (paFun_fListGetA (paFun_fListSubstA (paFun_proj 2) (paFun_proj 3)
              (paFun_proj 0))
              (paFun_proj 1)) (paFun_fListGetA (paFun_proj 0) (paFun_proj 1)))))
    refine paDefN_congr (fun p ↦ ?_) (paDef_all (paDef_all (paDef_all hbody)))
    refine forall_congr' fun idx₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 4) = (((0 : Fin 1).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ ?_
    split_ifs with he
    · constructor
      · rintro (⟨_, h⟩ | ⟨hne, _⟩) <;> [exact h; exact absurd he hne]
      · intro h; exact Or.inl ⟨he, h⟩
    · constructor
      · rintro (⟨heq, _⟩ | ⟨_, h⟩) <;> [exact absurd heq he; exact h]
      · intro h; exact Or.inr ⟨he, h⟩
  refine strong_ind1 hdef (fun c ih idx₀ u₀ v₀ hlt ↦ ?_) xs idx u v hidx
  by_cases hc : c = 0
  · subst hc; rw [fListLenA_zero] at hlt; exact absurd hlt (not_lt_zero_pam _)
  · rw [fConsA_eta hc, fListLenA_cons] at hlt
    rw [fConsA_eta hc, fListSubstA_cons, fListGetA_cons, fListGetA_cons]
    by_cases hi : idx₀ = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      rcases eq_zero_or_exists_succ idx₀ with rfl | ⟨r, rfl⟩
      · exact absurd rfl hi
      · rw [add_sub_cancel_right_pam]
        have hlt' : r < fListLenA (fListTailA c) :=
          lt_of_not_ge fun hge ↦ not_lt_of_ge (add_le_add_pam hge le_rfl) hlt
        exact ih (fListTailA c) (fListTailA_lt hc) r u₀ v₀ hlt'

end Helpers


section Subst2A

variable {M : Type} [PAStructure M] [PAModel M]

/-- Simultaneous 2-variable capture-avoiding substitution `(d, h) ↦ (x, y)` in `φ`
via a strictly fresh pivot `z`. -/
noncomputable def subst2A (d h x y φ : PAM M) : PAM M :=
  let z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  substA z y (substA d x (substA h z φ))

theorem paFun_subst2A {k : ℕ} {fd fh fx fy fφ : (Fin k → PAM M) → PAM M}
    (hd : PAFunN k fd) (hh : PAFunN k fh) (hx : PAFunN k fx) (hy : PAFunN k fy)
    (hφ : PAFunN k fφ) :
    PAFunN k (fun xs ↦ subst2A (fd xs) (fh xs) (fx xs) (fy xs) (fφ xs)) := by
  let fz := fun xs : Fin k → PAM M ↦
    max (freshVarA (fφ xs)) (max (max (fd xs) (fh xs)) (max (fx xs) (fy xs)) + 1)
  have hz : PAFunN k fz :=
    paFun_max (paFun_freshVarA hφ)
      (paFun_add (paFun_max (paFun_max hd hh) (paFun_max hx hy)) (paFun_const 1))
  exact paFun_substA hz hy (paFun_substA hd hx (paFun_substA hh hz hφ))

theorem subst2A_self (d h φ : PAM M) : subst2A d h d h φ = φ := by
  let z := max (freshVarA φ) (max (max d h) (max d h) + 1)
  have huz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  unfold subst2A; dsimp only
  rw [substA_self, substA_cancel huz, substA_self]

theorem subst2A_noop {d h x y φ : PAM M} (hfd : hasFreeA d φ = 0) (hfh : hasFreeA h φ = 0) :
    subst2A d h x y φ = φ := by
  unfold subst2A; dsimp only
  rw [substA_noop hfh, substA_noop hfd, substA_noop (hasFreeA_eq_zero_of_ge (le_max_left _ _))]

@[simp] theorem hasBoundA_subst2A (v d h x y φ : PAM M) :
    hasBoundA v (subst2A d h x y φ) = hasBoundA v φ := by
  simp only [subst2A, hasBoundA_substA]

theorem hasFreeA_subst2A_ne {v d h x y φ : PAM M} (hvx : v ≠ x) (hvy : v ≠ y)
    (hfr : hasFreeA v φ = 0 ∨ v = d ∨ v = h) (hbx : hasBoundA x φ = 0)
    (hby : hasBoundA y φ = 0) :
    hasFreeA v (subst2A d h x y φ) = 0 := by
  unfold subst2A
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have hzy : z ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  by_cases hvz : v = z
  · subst hvz
    exact hasFreeA_substA_self hzy (by rw [hasBoundA_substA, hasBoundA_substA]; exact hby)
  · rw [hasFreeA_substA_ne hvz hvy]
    by_cases hvd : v = d
    · subst hvd
      exact hasFreeA_substA_self hvx (by rw [hasBoundA_substA]; exact hbx)
    · rw [hasFreeA_substA_ne hvd hvx]
      by_cases hvh : v = h
      · subst hvh
        exact hasFreeA_substA_self hvz (hasBoundA_eq_zero_of_ge (le_max_left _ _))
      · rw [hasFreeA_substA_ne hvh hvz]
        rcases hfr with hf | rfl | rfl
        · exact hf
        · exact absurd rfl hvd
        · exact absurd rfl hvh

private theorem ite_pivot2_eq {d h x y a₁ a₂ u : PAM M}
    (hdh : d ≠ h) (ha1d : a₁ ≠ d) (ha1x : a₁ ≠ x) (ha2d : a₂ ≠ d) (ha2x : a₂ ≠ x)
    (hu1 : u ≠ a₁) (hu2 : u ≠ a₂) :
    (if (if (if u = h then a₁ else u) = d then x else if u = h then a₁ else u) = a₁
      then y else if (if u = h then a₁ else u) = d then x else if u = h then a₁ else u) =
    (if (if (if u = h then a₂ else u) = d then x else if u = h then a₂ else u) = a₂
      then y else if (if u = h then a₂ else u) = d then x else if u = h then a₂ else u) := by
  by_cases huh : u = h
  · simp only [huh, ↓reduceIte, ite_eq_right ha1d, ite_eq_right ha2d]
  · by_cases hud : u = d
    · simp only [hud, ↓reduceIte, ite_eq_right hdh, ite_eq_right ha1x.symm, ite_eq_right ha2x.symm]
    · simp only [huh, hud, ↓reduceIte, ite_eq_right hu1, ite_eq_right hu2]

private theorem fListSubstA_eq_pivot2 {d h x y w₁ w₂ xs : PAM M}
    (hdh : d ≠ h) (hw1d : w₁ ≠ d) (hw1h : w₁ ≠ h) (hw1x : w₁ ≠ x) (hw1y : w₁ ≠ y)
    (hw2d : w₂ ≠ d) (hw2h : w₂ ≠ h) (hw2x : w₂ ≠ x) (hw2y : w₂ ≠ y)
    (hu1 : fListHasA w₁ xs = 0) (hu2 : fListHasA w₂ xs = 0) :
    fListSubstA w₁ y (fListSubstA d x (fListSubstA h w₁ xs)) =
      fListSubstA w₂ y (fListSubstA d x (fListSubstA h w₂ xs)) := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ a₁ a₂ : PAM M,
      d₀ ≠ h₀ → a₁ ≠ d₀ → a₁ ≠ h₀ → a₁ ≠ x₀ → a₁ ≠ y₀ →
      a₂ ≠ d₀ → a₂ ≠ h₀ → a₂ ≠ x₀ → a₂ ≠ y₀ →
      fListHasA a₁ xs₀ = 0 → fListHasA a₂ xs₀ = 0 →
      fListSubstA a₁ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ a₁ xs₀)) =
        fListSubstA a₂ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ a₂ xs₀))) := by
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 1 ≠ zs 2 → zs 5 ≠ zs 1 → zs 5 ≠ zs 2 → zs 5 ≠ zs 3 → zs 5 ≠ zs 4 →
        zs 6 ≠ zs 1 → zs 6 ≠ zs 2 → zs 6 ≠ zs 3 → zs 6 ≠ zs 4 →
        fListHasA (zs 5) (zs 0) = 0 → fListHasA (zs 6) (zs 0) = 0 →
        fListSubstA (zs 5) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 5) (zs 0))) =
          fListSubstA (zs 6) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 6)
            (zs 0)))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 4)))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_fListSubstA (paFun_proj 5) (paFun_proj 4)
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3)
                (paFun_fListSubstA (paFun_proj 2) (paFun_proj 5) (paFun_proj 0))))
            (paFun_fListSubstA (paFun_proj 6) (paFun_proj 4)
              (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3)
                (paFun_fListSubstA (paFun_proj 2) (paFun_proj 6) (paFun_proj 0)))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2' ↦ ?_)
    xs d h x y w₁ w₂ hdh hw1d hw1h hw1x hw1y hw2d hw2h hw2x hw2y hu1 hu2
  by_cases hc : c = 0
  · subst hc; simp only [fListSubstA_zero]
  · rw [fConsA_eta hc] at hu1' hu2' ⊢
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    simp only [fListSubstA_cons]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ih (fListTailA c) (fListTailA_lt hc) d₀ h₀ x₀ y₀ a₁ a₂ hd₀
        ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1'.2 hu2'.2

private theorem substA_eq_pivot2 {d h x y w₁ w₂ φ : PAM M}
    (hdh : d ≠ h) (hw1d : w₁ ≠ d) (hw1h : w₁ ≠ h) (hw1x : w₁ ≠ x) (hw1y : w₁ ≠ y)
    (hw2d : w₂ ≠ d) (hw2h : w₂ ≠ h) (hw2x : w₂ ≠ x) (hw2y : w₂ ≠ y)
    (hu1 : usesVarA w₁ φ = 0) (hu2 : usesVarA w₂ φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    substA w₁ y (substA d x (substA h w₁ φ)) =
      substA w₂ y (substA d x (substA h w₂ φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ a₁ a₂ : PAM M,
      d₀ ≠ h₀ → a₁ ≠ d₀ → a₁ ≠ h₀ → a₁ ≠ x₀ → a₁ ≠ y₀ →
      a₂ ≠ d₀ → a₂ ≠ h₀ → a₂ ≠ x₀ → a₂ ≠ y₀ →
      usesVarA a₁ φ₀ = 0 → usesVarA a₂ φ₀ = 0 →
      hasBoundA d₀ φ₀ = 0 → hasBoundA h₀ φ₀ = 0 →
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 →
      substA a₁ y₀ (substA d₀ x₀ (substA h₀ a₁ φ₀)) =
        substA a₂ y₀ (substA d₀ x₀ (substA h₀ a₂ φ₀))) := by
    have hbody : PADefN 7 (fun zs : Fin 7 → PAM M ↦
        zs 1 ≠ zs 2 → zs 5 ≠ zs 1 → zs 5 ≠ zs 2 → zs 5 ≠ zs 3 → zs 5 ≠ zs 4 →
        zs 6 ≠ zs 1 → zs 6 ≠ zs 2 → zs 6 ≠ zs 3 → zs 6 ≠ zs 4 →
        usesVarA (zs 5) (zs 0) = 0 → usesVarA (zs 6) (zs 0) = 0 →
        hasBoundA (zs 1) (zs 0) = 0 → hasBoundA (zs 2) (zs 0) = 0 →
        hasBoundA (zs 3) (zs 0) = 0 → hasBoundA (zs 4) (zs 0) = 0 →
        substA (zs 5) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 5) (zs 0))) =
          substA (zs 6) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 6) (zs 0)))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 5) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 6) (paFun_proj 4)))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 0)) (paFun_const 0))
          (paDef_eq
            (paFun_substA (paFun_proj 5) (paFun_proj 4)
              (paFun_substA (paFun_proj 1) (paFun_proj 3)
                (paFun_substA (paFun_proj 2) (paFun_proj 5) (paFun_proj 0))))
            (paFun_substA (paFun_proj 6) (paFun_proj 4)
              (paFun_substA (paFun_proj 1) (paFun_proj 3)
                (paFun_substA (paFun_proj 2) (paFun_proj 6) (paFun_proj 0)))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_
    rw [show (0 : Fin 7) =
      ((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc,
      show (1 : Fin 7) = (((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (2 : Fin 7) = ((((Fin.last 2).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (3 : Fin 7) = (((Fin.last 3).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2' hbd' hbh' hbx'
      hby' ↦ ?_)
    φ d h x y w₁ w₂ hdh hw1d hw1h hw1x hw1y hw2d hw2h hw2x hw2y hu1 hu2 hbd hbh hbx hby
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · rw [substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz,
      substA_of_fTag_zero hz, substA_of_fTag_zero hz, substA_of_fTag_zero hz]
  · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [heq]; simp only [substA_eq]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.2.symm hu2'.2.symm
  · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [hmem]; simp only [substA_mem]
    congr 1
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.1.symm hu2'.1.symm
    · exact ite_pivot2_eq hd₀ ha1d ha1x ha2d ha2x hu1'.2.symm hu2'.2.symm
  · rw [hpred, usesVarA_pred] at hu1' hu2'
    rw [hpred]; simp only [substA_pred]
    congr 1
    exact fListSubstA_eq_pivot2 hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y hu1' hu2'
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, usesVarA_imp, bOrA_zero_iff] at hu1' hu2'
    rw [himp, hasBoundA_imp, bOrA_zero_iff] at hbd' hbh' hbx' hby'
    rw [himp]; simp only [substA_imp]
    rw [ih _ hlt1 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
          hu1'.1 hu2'.1 hbd'.1 hbh'.1 hbx'.1 hby'.1,
        ih _ hlt2 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
          hu1'.2 hu2'.2 hbd'.2 hbh'.2 hbx'.2 hby'.2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hu1' hu2'
    rw [hall, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd' hbh' hbx' hby'
    rw [hall]; simp only [substA_all, ite_eq_right hbh'.1.symm, ite_eq_right hbd'.1.symm,
      ite_eq_right hu1'.1.symm, ite_eq_right hu2'.1.symm]
    congr 1
    exact ih _ hlt2 d₀ h₀ x₀ y₀ a₁ a₂ hd₀ ha1d ha1h ha1x ha1y ha2d ha2h ha2x ha2y
      hu1'.2 hu2'.2 hbd'.2 hbh'.2 hbx'.2 hby'.2

theorem subst2A_eq_pivot {d h x y w φ : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (huw : usesVarA w φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0) :
    subst2A d h x y φ = substA w y (substA d x (substA h w φ)) := by
  unfold subst2A
  set z := max (freshVarA φ) (max (max d h) (max x y) + 1)
  have huz : usesVarA z φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hzd : z ≠ d := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzh : z ≠ h := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzx : z ≠ x := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  have hzy : z ≠ y := (ne_of_lt (lt_of_lt_of_le (lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_succ_self_pam _)) (le_max_right _ _))).symm
  exact substA_eq_pivot2 hdh hzd hzh hzx hzy hwd hwh hwx hwy huz huw hbd hbh hbx hby

private theorem ite_seq2_eq {d h x y u v w a : PAM M}
    (hwd : w ≠ d) (hwx : w ≠ x) (hwv : w ≠ v)
    (haw : a ≠ w) (hau : u = d ∨ u = h ∨ a ≠ u) :
    (if (if (if (if a = h then w else a) = d then x else if a = h then w else a) = w
        then y else if (if a = h then w else a) = d then x else if a = h then w else a) = u
      then v else
      if (if (if a = h then w else a) = d then x else if a = h then w else a) = w
        then y else if (if a = h then w else a) = d then x else if a = h then w else a) =
    if (if (if a = h then w else a) = d then if x = u then v else x
        else if a = h then w else a) = w
      then (if y = u then v else y)
      else if (if a = h then w else a) = d then if x = u then v else x
        else if a = h then w else a := by
  by_cases hah : a = h
  · simp only [hah, ↓reduceIte, ite_eq_right hwd]
  · by_cases had : a = d
    · have hdh : d ≠ h := fun hh => hah (had.trans hh)
      simp only [had, ↓reduceIte, ite_eq_right hdh, ite_eq_right hwx.symm]
      by_cases hxu : x = u
      · simp only [hxu, ↓reduceIte, ite_eq_right hwv.symm]
      · simp only [hxu, ↓reduceIte, ite_eq_right hwx.symm]
    · have hne_u : a ≠ u := by
        rcases hau with rfl | rfl | ha
        · exact had
        · exact hah
        · exact ha
      simp only [hah, had, ↓reduceIte, ite_eq_right haw, ite_eq_right hne_u]

private theorem fListSubstA_seq2 {d h x y u v w xs : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwu : w ≠ u) (hwv : w ≠ v) (huw : fListHasA w xs = 0)
    (hudh : u = d ∨ u = h ∨ fListHasA u xs = 0) :
    fListSubstA u v (fListSubstA w y (fListSubstA d x (fListSubstA h w xs))) =
      fListSubstA w (if y = u then v else y)
        (fListSubstA d (if x = u then v else x) (fListSubstA h w xs)) := by
  have hdef : PADef1 (fun xs₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ u₀ v₀ w₀ : PAM M,
      d₀ ≠ h₀ → w₀ ≠ d₀ → w₀ ≠ h₀ → w₀ ≠ x₀ → w₀ ≠ y₀ → w₀ ≠ u₀ → w₀ ≠ v₀ →
      fListHasA w₀ xs₀ = 0 → (u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ xs₀ = 0) →
      fListSubstA u₀ v₀ (fListSubstA w₀ y₀ (fListSubstA d₀ x₀ (fListSubstA h₀ w₀ xs₀))) =
        fListSubstA w₀ (if y₀ = u₀ then v₀ else y₀)
          (fListSubstA d₀ (if x₀ = u₀ then v₀ else x₀) (fListSubstA h₀ w₀ xs₀))) := by
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 1 ≠ zs 2 → zs 7 ≠ zs 1 → zs 7 ≠ zs 2 → zs 7 ≠ zs 3 → zs 7 ≠ zs 4 →
        zs 7 ≠ zs 5 → zs 7 ≠ zs 6 → fListHasA (zs 7) (zs 0) = 0 →
        (zs 5 = zs 1 ∨ zs 5 = zs 2 ∨ fListHasA (zs 5) (zs 0) = 0) →
        (zs 3 = zs 5 ∧ zs 4 = zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 6) (fListSubstA (zs 1) (zs 6) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 = zs 5 ∧ zs 4 ≠ zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 6) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 = zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 6) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 ≠ zs 5 ∧
          fListSubstA (zs 5) (zs 6)
            (fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0)))) =
            fListSubstA (zs 7) (zs 4) (fListSubstA (zs 1) (zs 3) (fListSubstA (zs 2) (zs 7)
              (zs 0))))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 5)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 6)))
        (paDef_imp (paDef_eq (paFun_fListHasA (paFun_proj 7) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 1))
            (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 2))
              (paDef_eq (paFun_fListHasA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 6) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 6) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))))
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_fListSubstA (paFun_proj 5) (paFun_proj 6)
                    (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                      (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                        (paFun_proj 2) (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_fListSubstA (paFun_proj 7) (paFun_proj 4)
                    (paFun_fListSubstA (paFun_proj 1) (paFun_proj 3) (paFun_fListSubstA
                      (paFun_proj 2) (paFun_proj 7) (paFun_proj 0))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦
      forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    by_cases hxu : x₀ = u₀ <;> by_cases hyu : y₀ = u₀
    · simp only [ite_eq_left hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hyu hne
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inl ⟨hxu, hyu, h⟩
    · simp only [ite_eq_left hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨_, hy, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact absurd hy hyu
        · exact h
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inr (Or.inl ⟨hxu, hyu, h⟩)
    · simp only [ite_eq_right hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, h⟩ | ⟨_, hne, _⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact h
        · exact absurd hyu hne
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨hxu, hyu, h⟩))
    · simp only [ite_eq_right hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy, _⟩ | ⟨_, _, h⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact absurd hy hyu
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨hxu, hyu, h⟩))
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh' ↦ ?_)
    xs d h x y u v w hdh hwd hwh hwx hwy hwu hwv huw hudh
  by_cases hc : c = 0
  · subst hc; simp only [fListSubstA_zero]
  · rw [fConsA_eta hc] at huw' hudh' ⊢
    rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at huw'
    have hudh_tail : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ (fListTailA c) = 0 := by
      rcases hudh' with rfl | rfl | hlu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [fListHasA_cons, bOrA_zero_iff] at hlu
        exact Or.inr (Or.inr hlu.2)
    simp only [fListSubstA_cons]
    congr 1
    · have hau : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHeadA c ≠ u₀ := by
        rcases hudh' with rfl | rfl | hlu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rw [fListHasA_cons, bOrA_zero_iff, bEqA_zero_iff] at hlu
          exact Or.inr (Or.inr hlu.1.symm)
      exact ite_seq2_eq hwd' hwx' hwv' huw'.1.symm hau
    · exact ih (fListTailA c) (fListTailA_lt hc) d₀ h₀ x₀ y₀ u₀ v₀ w₀
        hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh_tail

private theorem substA_seq2 {d h x y u v w φ : PAM M}
    (hdh : d ≠ h) (hwd : w ≠ d) (hwh : w ≠ h) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwu : w ≠ u) (hwv : w ≠ v) (huw : usesVarA w φ = 0)
    (hudh : u = d ∨ u = h ∨ usesVarA u φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (hbu : hasBoundA u φ = 0) (hbv : hasBoundA v φ = 0) :
    substA u v (substA w y (substA d x (substA h w φ))) =
      substA w (if y = u then v else y)
        (substA d (if x = u then v else x) (substA h w φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ d₀ h₀ x₀ y₀ u₀ v₀ w₀ : PAM M,
      d₀ ≠ h₀ → w₀ ≠ d₀ → w₀ ≠ h₀ → w₀ ≠ x₀ → w₀ ≠ y₀ → w₀ ≠ u₀ → w₀ ≠ v₀ →
      usesVarA w₀ φ₀ = 0 → (u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ φ₀ = 0) →
      hasBoundA d₀ φ₀ = 0 → hasBoundA h₀ φ₀ = 0 →
      hasBoundA x₀ φ₀ = 0 → hasBoundA y₀ φ₀ = 0 →
      hasBoundA u₀ φ₀ = 0 → hasBoundA v₀ φ₀ = 0 →
      substA u₀ v₀ (substA w₀ y₀ (substA d₀ x₀ (substA h₀ w₀ φ₀))) =
        substA w₀ (if y₀ = u₀ then v₀ else y₀)
          (substA d₀ (if x₀ = u₀ then v₀ else x₀) (substA h₀ w₀ φ₀))) := by
    have hbody : PADefN 8 (fun zs : Fin 8 → PAM M ↦
        zs 1 ≠ zs 2 → zs 7 ≠ zs 1 → zs 7 ≠ zs 2 → zs 7 ≠ zs 3 → zs 7 ≠ zs 4 →
        zs 7 ≠ zs 5 → zs 7 ≠ zs 6 → usesVarA (zs 7) (zs 0) = 0 →
        (zs 5 = zs 1 ∨ zs 5 = zs 2 ∨ usesVarA (zs 5) (zs 0) = 0) →
        hasBoundA (zs 1) (zs 0) = 0 → hasBoundA (zs 2) (zs 0) = 0 →
        hasBoundA (zs 3) (zs 0) = 0 → hasBoundA (zs 4) (zs 0) = 0 →
        hasBoundA (zs 5) (zs 0) = 0 → hasBoundA (zs 6) (zs 0) = 0 →
        (zs 3 = zs 5 ∧ zs 4 = zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 6) (substA (zs 1) (zs 6) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 = zs 5 ∧ zs 4 ≠ zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 4) (substA (zs 1) (zs 6) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 = zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 6) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7) (zs 0)))) ∨
        (zs 3 ≠ zs 5 ∧ zs 4 ≠ zs 5 ∧
          substA (zs 5) (zs 6) (substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7)
            (zs 0)))) =
            substA (zs 7) (zs 4) (substA (zs 1) (zs 3) (substA (zs 2) (zs 7) (zs 0))))) :=
      paDef_imp (paDef_not (paDef_eq (paFun_proj 1) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 1)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 2)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 3)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 4)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 5)))
        (paDef_imp (paDef_not (paDef_eq (paFun_proj 7) (paFun_proj 6)))
        (paDef_imp (paDef_eq (paFun_usesVarA (paFun_proj 7) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 1))
            (paDef_or (paDef_eq (paFun_proj 5) (paFun_proj 2))
              (paDef_eq (paFun_usesVarA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 2) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 3) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 4) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 5) (paFun_proj 0)) (paFun_const 0))
        (paDef_imp (paDef_eq (paFun_hasBoundA (paFun_proj 6) (paFun_proj 0)) (paFun_const 0))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 6)
                    (paFun_substA (paFun_proj 1) (paFun_proj 6) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_eq (paFun_proj 3) (paFun_proj 5))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 4)
                    (paFun_substA (paFun_proj 1) (paFun_proj 6) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
          (paDef_or
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_eq (paFun_proj 4) (paFun_proj 5))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 6)
                    (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0)))))))
            (paDef_and (paDef_not (paDef_eq (paFun_proj 3) (paFun_proj 5)))
              (paDef_and (paDef_not (paDef_eq (paFun_proj 4) (paFun_proj 5)))
                (paDef_eq
                  (paFun_substA (paFun_proj 5) (paFun_proj 6)
                    (paFun_substA (paFun_proj 7) (paFun_proj 4)
                      (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                        (paFun_proj 7) (paFun_proj 0)))))
                  (paFun_substA (paFun_proj 7) (paFun_proj 4)
                    (paFun_substA (paFun_proj 1) (paFun_proj 3) (paFun_substA (paFun_proj 2)
                      (paFun_proj 7) (paFun_proj 0))))))))))))))))))))))))
    refine paDefN_congr (fun p ↦ ?_)
      (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all (paDef_all hbody)))))))
    refine forall_congr' fun d₀ ↦ forall_congr' fun h₀ ↦ forall_congr' fun x₀ ↦
      forall_congr' fun y₀ ↦ forall_congr' fun u₀ ↦ forall_congr' fun v₀ ↦
      forall_congr' fun w₀ ↦ ?_
    rw [show (0 : Fin 8) =
      (((((((0 : Fin 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
      from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
      show (1 : Fin 8) =
        ((((((Fin.last 1).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last,
      show (2 : Fin 8) = (((((Fin.last 2).castSucc).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last,
      show (3 : Fin 8) = ((((Fin.last 3).castSucc).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (4 : Fin 8) = (((Fin.last 4).castSucc).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (5 : Fin 8) = ((Fin.last 5).castSucc).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      show (6 : Fin 8) = (Fin.last 6).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last,
      show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    by_cases hxu : x₀ = u₀ <;> by_cases hyu : y₀ = u₀
    · simp only [ite_eq_left hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact h
        · exact absurd hyu hne
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inl ⟨hxu, hyu, h⟩
    · simp only [ite_eq_left hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨_, hy, _⟩ | ⟨_, _, h⟩ | ⟨hne, _⟩ | ⟨hne, _⟩)
        · exact absurd hy hyu
        · exact h
        · exact absurd hxu hne
        · exact absurd hxu hne
      · intro h; exact Or.inr (Or.inl ⟨hxu, hyu, h⟩)
    · simp only [ite_eq_right hxu, ite_eq_left hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, h⟩ | ⟨_, hne, _⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact h
        · exact absurd hyu hne
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨hxu, hyu, h⟩))
    · simp only [ite_eq_right hxu, ite_eq_right hyu]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy, _⟩ | ⟨_, _, h⟩)
        · exact absurd hx hxu
        · exact absurd hx hxu
        · exact absurd hy hyu
        · exact h
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨hxu, hyu, h⟩))
  refine strong_ind1 hdef
    (fun c ih d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh'
      hbd' hbh' hbx' hby' hbu' hbv' ↦ ?_)
    φ d h x y u v w hdh hwd hwh hwx hwy hwu hwv huw hudh hbd hbh hbx hby hbu hbv
  rcases fCasesA c with hz | heq | hmem | hpred | himp | hall
  · simp only [substA_of_fTag_zero hz]
  · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huw'
    have ha1 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg1A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.1.symm)
    have ha2 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg2A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq, usesVarA_eq, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.2.symm)
    rw [heq]; simp only [substA_eq]
    exact congrArg₂ fEqA (ite_seq2_eq hwd' hwx' hwv' huw'.1.symm ha1)
      (ite_seq2_eq hwd' hwx' hwv' huw'.2.symm ha2)
  · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at huw'
    have ha1 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg1A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.1.symm)
    have ha2 : u₀ = d₀ ∨ u₀ = h₀ ∨ fArg2A c ≠ u₀ := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hmem, usesVarA_mem, bOrA_zero_iff, bEqA_zero_iff, bEqA_zero_iff] at hu
        exact Or.inr (Or.inr hu.2.symm)
    rw [hmem]; simp only [substA_mem]
    exact congrArg₂ fMemA (ite_seq2_eq hwd' hwx' hwv' huw'.1.symm ha1)
      (ite_seq2_eq hwd' hwx' hwv' huw'.2.symm ha2)
  · rw [hpred, usesVarA_pred] at huw'
    have hudh_p : u₀ = d₀ ∨ u₀ = h₀ ∨ fListHasA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hpred, usesVarA_pred] at hu; exact Or.inr (Or.inr hu)
    rw [hpred]; simp only [substA_pred]
    congr 1
    exact fListSubstA_seq2 hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw' hudh_p
  · have hlt1 : fArg1A c < c := by simpa only [← himp] using lt_fImpA_left (fArg1A c) (fArg2A c)
    have hlt2 : fArg2A c < c := by simpa only [← himp] using lt_fImpA_right (fArg1A c) (fArg2A c)
    rw [himp, usesVarA_imp, bOrA_zero_iff] at huw'
    rw [himp, hasBoundA_imp, bOrA_zero_iff] at hbd' hbh' hbx' hby' hbu' hbv'
    have hudh1 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg1A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact Or.inr (Or.inr hu.1)
    have hudh2 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [himp, usesVarA_imp, bOrA_zero_iff] at hu; exact Or.inr (Or.inr hu.2)
    rw [himp]; simp only [substA_imp]
    rw [ih _ hlt1 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.1 hudh1
          hbd'.1 hbh'.1 hbx'.1 hby'.1 hbu'.1 hbv'.1,
        ih _ hlt2 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh2
          hbd'.2 hbh'.2 hbx'.2 hby'.2 hbu'.2 hbv'.2]
  · have hlt2 : fArg2A c < c := by simpa only [← hall] using lt_fAllA_right (fArg1A c) (fArg2A c)
    rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at huw'
    rw [hall, hasBoundA_all, bOrA_zero_iff, bEqA_zero_iff] at hbd' hbh' hbx' hby' hbu' hbv'
    have hudh2 : u₀ = d₀ ∨ u₀ = h₀ ∨ usesVarA u₀ (fArg2A c) = 0 := by
      rcases hudh' with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hall, usesVarA_all, bOrA_zero_iff, bEqA_zero_iff] at hu; exact Or.inr (Or.inr hu.2)
    rw [hall]; simp only [substA_all, ite_eq_right hbh'.1.symm, ite_eq_right hbd'.1.symm,
      ite_eq_right huw'.1.symm, ite_eq_right hbu'.1.symm]
    congr 1
    exact ih _ hlt2 d₀ h₀ x₀ y₀ u₀ v₀ w₀ hd₀ hwd' hwh' hwx' hwy' hwu' hwv' huw'.2 hudh2
      hbd'.2 hbh'.2 hbx'.2 hby'.2 hbu'.2 hbv'.2

theorem substA_subst2A {d h x y u v φ : PAM M}
    (hdh : d ≠ h) (hudh : u = d ∨ u = h ∨ usesVarA u φ = 0)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx : hasBoundA x φ = 0) (hby : hasBoundA y φ = 0)
    (hbu : hasBoundA u φ = 0) (hbv : hasBoundA v φ = 0) :
    substA u v (subst2A d h x y φ) =
      subst2A d h (if x = u then v else x) (if y = u then v else y) φ := by
  let W := max (freshVarA φ) (max (max d h) (max (max x y) (max u v)) + 1)
  have huW : usesVarA W φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hWm : max (max d h) (max (max x y) (max u v)) < W :=
    lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)
  have hWd : W ≠ d :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hWm)).symm
  have hWh : W ≠ h :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hWm)).symm
  have hWx : W ≠ x := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWy : W ≠ y := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWu : W ≠ u := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWv : W ≠ v := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWx' : W ≠ if x = u then v else x := by split_ifs <;> [exact hWv; exact hWx]
  have hWy' : W ≠ if y = u then v else y := by split_ifs <;> [exact hWv; exact hWy]
  have hbx' : hasBoundA (if x = u then v else x) φ = 0 := by split_ifs <;> [exact hbv; exact hbx]
  have hby' : hasBoundA (if y = u then v else y) φ = 0 := by split_ifs <;> [exact hbv; exact hby]
  rw [subst2A_eq_pivot hdh hWd hWh hWx hWy huW hbd hbh hbx hby,
      subst2A_eq_pivot hdh hWd hWh hWx' hWy' huW hbd hbh hbx' hby']
  exact substA_seq2 hdh hWd hWh hWx hWy hWu hWv huW hudh hbd hbh hbx hby hbu hbv

theorem ndProvA_subst2A_leibniz {Ax : PAM M → Prop} (hAx : PADef1 Ax)
    (Γ d h x₁ y₁ x₂ y₂ φ : PAM M)
    (hdh : d ≠ h)
    (hbd : hasBoundA d φ = 0) (hbh : hasBoundA h φ = 0)
    (hbx1 : hasBoundA x₁ φ = 0) (hby1 : hasBoundA y₁ φ = 0)
    (hbx2 : hasBoundA x₂ φ = 0) (hby2 : hasBoundA y₂ φ = 0) :
    NDProvA Ax Γ (fImpA (fEqA x₁ x₂) (fImpA (fEqA y₁ y₂)
      (fImpA (subst2A d h x₁ y₁ φ) (subst2A d h x₂ y₂ φ)))) := by
  let W := max (freshVarA φ) (max (max d h) (max (max x₁ y₁) (max x₂ y₂)) + 1)
  have huW : usesVarA W φ = 0 := usesVarA_eq_zero_of_ge (le_max_left _ _)
  have hbW : hasBoundA W φ = 0 := hasBoundA_eq_zero_of_usesVarA huW
  have hWm : max (max d h) (max (max x₁ y₁) (max x₂ y₂)) < W :=
    lt_of_lt_of_le (lt_succ_self_pam _) (le_max_right _ _)
  have hWd : W ≠ d :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hWm)).symm
  have hWh : W ≠ h :=
    (ne_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hWm)).symm
  have hWx1 : W ≠ x₁ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWy1 : W ≠ y₁ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hWm)).symm
  have hWx2 : W ≠ x₂ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  have hWy2 : W ≠ y₂ := (ne_of_lt (lt_of_le_of_lt
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hWm)).symm
  rw [subst2A_eq_pivot hdh hWd hWh hWx1 hWy1 huW hbd hbh hbx1 hby1,
      subst2A_eq_pivot hdh hWd hWh hWx2 hWy2 huW hbd hbh hbx2 hby2]
  let φ₁ := substA h W φ
  have hleib1 : NDProvA Ax (fConsA (fEqA x₁ x₂) 0)
      (fImpA (substA d x₁ φ₁) (substA d x₂ φ₁)) := by
    have hl := ndProvA_leibniz hAx (fConsA (fEqA x₁ x₂) 0) d x₁ x₂ φ₁
      (by simp only [φ₁, hasBoundA_substA, hbd])
      (by simp only [φ₁, hasBoundA_substA, hbx1])
      (by simp only [φ₁, hasBoundA_substA, hbx2])
    exact ndProvA_impE hl (ndProvA_hyp (ctxMemA_head _ 0))
  have hfrW : CtxFreshA W (fConsA (fEqA x₁ x₂) 0) := by
    rw [ctxFreshA_cons_iff]
    refine ⟨?_, ctxFreshA_zero _⟩
    simp [hasFreeA_eq, bOrA_zero_iff, bEqA_zero_iff, hWx1, hWx2]
  have hstep1 : NDProvA Ax (fConsA (fEqA x₁ x₂) 0)
      (fImpA (substA W y₁ (substA d x₁ φ₁)) (substA W y₁ (substA d x₂ φ₁))) := by
    have hs := ndProvA_substAtom hAx hfrW (x := W) (y := y₁)
      (by simp only [φ₁, hasBoundA_imp, hasBoundA_substA, bOrA_zero_iff]; exact ⟨hbW, hbW⟩)
      (by simp only [φ₁, hasBoundA_imp, hasBoundA_substA, bOrA_zero_iff]; exact ⟨hby1, hby1⟩)
      hleib1
    simpa only [substA_imp] using hs
  have hstep2 : NDProvA Ax (fConsA (fEqA y₁ y₂) 0)
      (fImpA (substA W y₁ (substA d x₂ φ₁)) (substA W y₂ (substA d x₂ φ₁))) := by
    have hl := ndProvA_leibniz hAx (fConsA (fEqA y₁ y₂) 0) W y₁ y₂ (substA d x₂ φ₁)
      (by simp only [φ₁, hasBoundA_substA, hbW])
      (by simp only [φ₁, hasBoundA_substA, hby1])
      (by simp only [φ₁, hasBoundA_substA, hby2])
    exact ndProvA_impE hl (ndProvA_hyp (ctxMemA_head _ 0))
  refine ndProvA_impI (ndProvA_impI (ndProvA_impI ?_))
  let Δ := fConsA (substA W y₁ (substA d x₁ φ₁))
    (fConsA (fEqA y₁ y₂) (fConsA (fEqA x₁ x₂) Γ))
  have hdx : CtxSubsetA (fConsA (fEqA x₁ x₂) 0) Δ := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact ctxMemA_tail (ctxMemA_tail (ctxMemA_head _ Γ))
    · exact False.elim ((ctxMemA_zero_iff χ).mp h0)
  have hdy : CtxSubsetA (fConsA (fEqA y₁ y₂) 0) Δ := by
    intro χ hχ
    rw [ctxMemA_cons_iff] at hχ
    rcases hχ with rfl | h0
    · exact ctxMemA_tail (ctxMemA_head _ _)
    · exact False.elim ((ctxMemA_zero_iff χ).mp h0)
  have hm1 := ndProvA_impE (ndProvA_weaken hdx hstep1) (ndProvA_hyp (ctxMemA_head _ _))
  exact ndProvA_impE (ndProvA_weaken hdy hstep2) hm1

end Subst2A

end OpenTuring.ClassicalProof.Arithmetic.Internal
