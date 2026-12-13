/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Division

/-! Cantor pairing in PA models. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-! ### Triangular Numbers and Cantor Pairing -/

section ClassicalCantor

/-- Triangular number `n * (n + 1) / 2` in any `L_arith`-structure. -/
noncomputable def triA (A : Type*) [L_arith.Structure A] (n : A) : A :=
  divA A (mulA A n (succA A n)) (ofNatA A 2)

/-- Cantor pairing `cPairA A x y = tri (x + y) + x`. -/
noncomputable def cPairA (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  addA A (triA A (addA A x y)) x

open Classical in
/-- Cantor unpairing `(x, y)` in any `L_arith`-structure. -/
noncomputable def cUnpairA (A : Type*) [L_arith.Structure A] (z : A) : A × A :=
  let s : A :=
    if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
        ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
    then Classical.choose h else zeroA A
  let x := subA A z (triA A s)
  (x, subA A s x)

noncomputable def cFstA (A : Type*) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).1
noncomputable def cSndA (A : Type*) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).2

end ClassicalCantor

section CantorPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_tri : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (triA A) (arguments 0)) :=
  (FiniteDefinableFunction.app₂ (pa_definableFun2_div hPA) ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.proj 0) definable_succ)) (FiniteDefinableFunction.const (ofNatA A 2)))

theorem pa_definableFun2_cPair :
    FiniteDefinableFunction L_arith A (fun xs : Fin 2 → A => cPairA A (xs 0) (xs 1)) :=
  definable_add.app₂ ((pa_definableFun1_tri hPA).comp definable_add) (.proj 0)

theorem pa_even_mul_succ (n : A) : ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t := by
  refine pa_induction hPA (P := fun n => ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t)
    ?_ ?_ ?_ n
  · exact FiniteDefinable.ex
      ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (tSucc (bvarA 0))) (tMul (numTerm 2) (bvarA 1)),
        by
          simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
          intro n t
          simp only [Fin.init_def, Fin.append_right_nil (hv := rfl), Fin.cast_refl, Function.comp_id]
          simp [eqFA, BoundedFormula.realize_bdEqual, bvarA, Term.realize_var,
          realize_tMul, realize_tSucc, realize_numTerm, snoc_apply']⟩
  · exact ⟨zeroA A, by rw [pa_zero_mul hPA, (basicLaws_of_model hPA).mul_zero]⟩
  · rintro m ⟨t, ht⟩
    refine ⟨addA A t (succA A m), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    have h2m : mulA A (ofNatA A 2) (succA A m) = addA A (succA A m) (succA A m) := by
      rw [h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
    calc mulA A (succA A m) (succA A (succA A m))
        = addA A (mulA A (succA A m) (succA A m)) (succA A m) := (basicLaws_of_model hPA).mul_succ _ _
      _ = addA A (addA A (mulA A m (succA A m)) (succA A m)) (succA A m) := by
            rw [pa_succ_mul hPA]
      _ = addA A (mulA A m (succA A m)) (addA A (succA A m) (succA A m)) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (ofNatA A 2) t) (mulA A (ofNatA A 2) (succA A m)) := by
            rw [ht, h2m]
      _ = mulA A (ofNatA A 2) (addA A t (succA A m)) := (pa_mul_add hPA _ _ _).symm

theorem pa_mul_two_tri (n : A) : mulA A (ofNatA A 2) (triA A n) = mulA A n (succA A n) := by
  rcases pa_even_mul_succ hPA n with ⟨t, ht⟩
  have h2ne : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  have hdiv : divA A (mulA A n (succA A n)) (ofNatA A 2) = t := by
    rw [ht]; exact pa_div_mul_cancel_left hPA h2ne
  rw [triA, hdiv, ht]

theorem pa_tri_zero : triA A (zeroA A) = zeroA A := by
  have h2ne : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  have h := pa_mul_two_tri hPA (zeroA A)
  rw [pa_zero_mul hPA] at h
  rcases (pa_mul_eq_zero_iff hPA).mp h with h2z | htz
  · exact False.elim (h2ne h2z)
  · exact htz

theorem pa_tri_succ (n : A) : triA A (succA A n) = addA A (triA A n) (succA A n) := by
  have h2ne : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  have h1 := pa_mul_two_tri hPA (succA A n)
  have h2 : mulA A (ofNatA A 2) (addA A (triA A n) (succA A n)) =
      mulA A (succA A n) (succA A (succA A n)) := by
    have h2def : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [pa_mul_add hPA, pa_mul_two_tri hPA n]
    calc addA A (mulA A n (succA A n)) (mulA A (ofNatA A 2) (succA A n))
        = addA A (mulA A n (succA A n)) (addA A (succA A n) (succA A n)) := by
            rw [h2def, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = addA A (addA A (mulA A n (succA A n)) (succA A n)) (succA A n) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (succA A n) (succA A n)) (succA A n) := by
            rw [← pa_succ_mul hPA]
      _ = mulA A (succA A n) (succA A (succA A n)) := ((basicLaws_of_model hPA).mul_succ _ _).symm
  have hmul := h1.trans h2.symm
  -- Cancel `ofNatA A 2` via `divA _ 2`:
  have hdiv := congrArg (fun x => divA A x (ofNatA A 2)) hmul
  simpa only [pa_div_mul_cancel_left hPA h2ne] using hdiv

theorem pa_lt_tri_succ (n : A) : ltA A n (triA A (succA A n)) := by
  refine ⟨triA A n, ?_⟩
  rw [pa_tri_succ hPA, pa_add_comm hPA (triA A n) (succA A n), (basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]

theorem pa_tri_mono {m n : A} (h : leA A m n) : leA A (triA A m) (triA A n) := by
  rcases h with ⟨d, rfl⟩
  have hP : ∀ k : A, leA A (triA A m) (triA A (addA A m k)) := by
    refine pa_induction hPA ?_ ?_ ?_
    · exact (FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.const (triA A m)) ((FiniteDefinableFunction.comp (pa_definableFun1_tri hPA) ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const m) (FiniteDefinableFunction.proj 0))))))
    · rw [(basicLaws_of_model hPA).add_zero]; exact pa_le_refl hPA _
    · intro k ih
      rw [(basicLaws_of_model hPA).add_succ, pa_tri_succ hPA]
      exact pa_le_trans hPA ih ⟨succA A (addA A m k), rfl⟩
  exact hP d

theorem pa_cUnpair_cPair (x y : A) : cUnpairA A (cPairA A x y) = (x, y) := by
  classical
  let z := cPairA A x y
  let s₀ := addA A x y
  have hz_lt : ltA A z (triA A (succA A s₀)) := by
    rw [pa_tri_succ hPA]
    have hlt_xy : ltA A x (succA A s₀) := ⟨y, by rw [(basicLaws_of_model hPA).add_succ]⟩
    rcases hlt_xy with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    dsimp only [z, cPairA]
    rw [pa_add_assoc hPA, hw]
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun t => ltA A z (triA A (succA A t)))) (arguments 0)) :=
    (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.const z) ((FiniteDefinableFunction.comp (pa_definableFun1_tri hPA) definable_succ)))
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨s₀, hz_lt⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_eq_s0 : s = s₀ := by
    rcases pa_lt_trichotomy hPA s s₀ with hlt | h_eq | hgt
    · -- `s < s₀` ⇒ `s + 1 ≤ s₀` ⇒ `triA (s+1) ≤ triA s₀ ≤ z`, contradicting `z < triA (s+1)`
      rcases hlt with ⟨d, hd⟩
      have hle1 : leA A (succA A s) s₀ := ⟨d, by rw [← hd, (basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]⟩
      have hle2 : leA A (triA A (succA A s)) (triA A s₀) := pa_tri_mono hPA hle1
      have hle3 : leA A (triA A s₀) z := ⟨x, rfl⟩
      have hself : ltA A z z := pa_lt_of_lt_of_le hPA hs_spec.1 (pa_le_trans hPA hle2 hle3)
      exact False.elim (pa_lt_irrefl hPA z hself)
    · exact h_eq
    · exact False.elim (hs_spec.2 s₀ hgt hz_lt)
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  change (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)),
        subA A (if h : _ then Classical.choose h else zeroA A)
          (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)))) = (x, y)
  rw [hs_def, hs_eq_s0]
  have hx' : subA A z (triA A s₀) = x := pa_sub_add_cancel hPA (triA A s₀) x
  have hy' : subA A s₀ x = y := pa_sub_add_cancel hPA x y
  rw [hx', hy']

theorem pa_cPair_cUnpair (z : A) : cPairA A (cFstA A z) (cSndA A z) = z := by
  classical
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun t => ltA A z (triA A (succA A t)))) (arguments 0)) :=
    (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.const z) ((FiniteDefinableFunction.comp (pa_definableFun1_tri hPA) definable_succ)))
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨z, pa_lt_tri_succ hPA z⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  have htri_le : leA A (triA A s) z := by
    rcases pa_cases hPA s with hs0 | ⟨s', hs'⟩
    · rw [hs0, pa_tri_zero hPA]; exact pa_zero_le hPA z
    · have hlt' : ltA A s' s := ⟨zeroA A, by rw [hs', (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
      have hnot : ¬ ltA A z (triA A s) := by simpa only [← hs'] using hs_spec.2 s' hlt'
      rcases pa_le_total hPA (triA A s) z with hle | hlt
      · exact hle
      · by_cases heq : z = triA A s
        · exact heq ▸ pa_le_refl hPA _
        · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, heq⟩))
  have hx_lt : ltA A (subA A z (triA A s)) (succA A s) := by
    have hlt1 : ltA A z (triA A (succA A s)) := hs_spec.1
    rw [pa_tri_succ hPA] at hlt1
    conv at hlt1 => lhs; rw [← pa_add_sub_of_le htri_le]
    rcases hlt1 with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [pa_add_assoc hPA] at hw
    exact pa_add_left_cancel hPA hw
  have hx_le : leA A (subA A z (triA A s)) s := (pa_lt_succ_iff_le hPA).mp hx_lt
  have hxy : addA A (subA A z (triA A s)) (subA A s (subA A z (triA A s))) = s :=
    pa_add_sub_of_le hx_le
  change cPairA A (subA A z (triA A _)) (subA A _ (subA A z (triA A _))) = z
  rw [hs_def]
  simp only [cPairA, hxy]
  exact pa_add_sub_of_le htri_le

theorem pa_cPair_inj {x₁ y₁ x₂ y₂ : A} (h : cPairA A x₁ y₁ = cPairA A x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg (cUnpairA A) h
  rw [pa_cUnpair_cPair hPA, pa_cUnpair_cPair hPA] at h1
  exact Prod.ext_iff.mp h1

theorem pa_definableFun1_cFst :
    FiniteDefinableFunction L_arith A (fun xs : Fin 1 → A => cFstA A (xs 0)) := by
  refine FiniteDefinable.equiv (fun xs => ?_)
    (FiniteDefinable.ex (R := fun xs y => cPairA A (xs 1) y = xs 0)
      (FiniteDefinable.reindex ![1, 2, 0] (pa_definableFun2_cPair hPA)))
  change cFstA A (xs 0) = xs 1 ↔ ∃ y, cPairA A (xs 1) y = xs 0
  constructor
  · intro hx
    exact ⟨cSndA A (xs 0), by rw [← hx, pa_cPair_cUnpair hPA]⟩
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact congrArg Prod.fst (pa_cUnpair_cPair hPA (xs 1) y)

theorem pa_definableFun1_cSnd :
    FiniteDefinableFunction L_arith A (fun xs : Fin 1 → A => cSndA A (xs 0)) := by
  refine FiniteDefinable.equiv (fun xs => ?_)
    (FiniteDefinable.ex (R := fun xs x => cPairA A x (xs 1) = xs 0)
      (FiniteDefinable.reindex ![2, 1, 0] (pa_definableFun2_cPair hPA)))
  change cSndA A (xs 0) = xs 1 ↔ ∃ x, cPairA A x (xs 1) = xs 0
  constructor
  · intro hy
    exact ⟨cFstA A (xs 0), by rw [← hy, pa_cPair_cUnpair hPA]⟩
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact congrArg Prod.snd (pa_cUnpair_cPair hPA x (xs 1))

theorem pa_cFst_le (z : A) : leA A (cFstA A z) z := by
  have hz : z = addA A (triA A (addA A (cFstA A z) (cSndA A z))) (cFstA A z) :=
    (pa_cPair_cUnpair hPA z).symm
  exact ⟨triA A (addA A (cFstA A z) (cSndA A z)), by rw [pa_add_comm hPA]; exact hz.symm⟩

theorem pa_cSnd_le (z : A) : leA A (cSndA A z) z := by
  by_cases hz0 : z = zeroA A
  · subst hz0
    have h0 : cPairA A (zeroA A) (zeroA A) = zeroA A := by
      simp [cPairA, (basicLaws_of_model hPA).add_zero, pa_tri_zero hPA]
    have hs0 := (congrArg (fun t => (cUnpairA A t).2) h0).symm
    rw [pa_cUnpair_cPair hPA] at hs0
    change cSndA A (zeroA A) = zeroA A at hs0
    rw [hs0]; exact pa_zero_le hPA _
  · have htri : leA A (cSndA A z) (cPairA A (cFstA A z) (cSndA A z)) := by
      have h1 : leA A (cSndA A z) (addA A (cFstA A z) (cSndA A z)) :=
        ⟨cFstA A z, pa_add_comm hPA _ _⟩
      rcases pa_cases hPA (addA A (cFstA A z) (cSndA A z)) with hxy0 | ⟨u, hu⟩
      · have he := (pa_add_eq_zero_iff hPA).mp hxy0
        have hc : cPairA A (cFstA A z) (cSndA A z) = zeroA A := by
          rw [cPairA, hxy0, pa_tri_zero hPA, he.1, (basicLaws_of_model hPA).add_zero]
        rw [pa_cPair_cUnpair hPA] at hc
        exact False.elim (hz0 hc)
      · have hle_tri : leA A (addA A (cFstA A z) (cSndA A z))
            (triA A (addA A (cFstA A z) (cSndA A z))) := by
          rw [hu]
          rcases pa_lt_tri_succ hPA u with ⟨w, hw⟩
          exact ⟨w, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hw]⟩
        exact pa_le_trans hPA (pa_le_trans hPA h1 hle_tri) ⟨cFstA A z, rfl⟩
    simpa only [pa_cPair_cUnpair hPA] using htri

end CantorPA

section PairQuantifiers

variable {A : Type*} [L_arith.Structure A]

theorem pa_definable_of_pair (hPA : A ⊨ PA) {R : (Fin 2 → A) → Prop}
    (h : FiniteDefinable L_arith A (fun xs : Fin 1 → A => R ![cFstA A (xs 0), cSndA A (xs 0)])) :
    FiniteDefinable L_arith A R := by
  refine FiniteDefinable.equiv (fun xs => ?_)
    (h.comp (P := fun w => R ![cFstA A w, cSndA A w]) (pa_definableFun2_cPair hPA))
  have hup := pa_cUnpair_cPair hPA (xs 0) (xs 1)
  have hf : cFstA A (cPairA A (xs 0) (xs 1)) = xs 0 := (Prod.ext_iff.mp hup).1
  have hs : cSndA A (cPairA A (xs 0) (xs 1)) = xs 1 := (Prod.ext_iff.mp hup).2
  rw [hf, hs]
  have eta : ![xs 0, xs 1] = xs := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i <;> rfl
  rw [eta]

theorem pa_definable1_ex (hPA : A ⊨ PA) {R : A → A → Prop}
    (h : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun w => R (cFstA A w) (cSndA A w))) (arguments 0))) :
    FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (fun x => ∃ y : A, R x y) (arguments 0)) :=
  FiniteDefinable.ex (pa_definable_of_pair hPA h)

theorem pa_definable_ex_pair (hPA : A ⊨ PA) {R : (Fin 1 → A) → A → A → Prop}
    (h : FiniteDefinable L_arith A (fun xs : Fin 1 → A =>
      R ![cFstA A (xs 0)] (cFstA A (cSndA A (xs 0))) (cSndA A (cSndA A (xs 0))))) :
    FiniteDefinable L_arith A (fun xs => ∃ y z : A, R xs y z) := by
  have h2 : FiniteDefinable L_arith A (fun xs : Fin 2 → A =>
      R ![xs 0] (cFstA A (xs 1)) (cSndA A (xs 1))) := pa_definable_of_pair hPA h
  refine FiniteDefinable.equiv (fun xs => ?_)
    (FiniteDefinable.ex (R := fun xs w => R xs (cFstA A w) (cSndA A w)) (by
      apply FiniteDefinable.equiv _ h2
      intro ys
      have hinit : Fin.init ys = ![ys 0] := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi; rfl
      rw [hinit]
      rfl))
  constructor
  · rintro ⟨y, z, hyz⟩
    refine ⟨cPairA A y z, ?_⟩
    have hup := pa_cUnpair_cPair hPA y z
    change R xs (cUnpairA A (cPairA A y z)).1 (cUnpairA A (cPairA A y z)).2
    rw [hup]; exact hyz
  · rintro ⟨w, hw⟩
    exact ⟨cFstA A w, cSndA A w, hw⟩

theorem pa_definable_all_pair (hPA : A ⊨ PA) {R : (Fin 1 → A) → A → A → Prop}
    (h : FiniteDefinable L_arith A (fun xs : Fin 1 → A =>
      R ![cFstA A (xs 0)] (cFstA A (cSndA A (xs 0))) (cSndA A (cSndA A (xs 0))))) :
    FiniteDefinable L_arith A (fun xs => ∀ y z : A, R xs y z) := by
  refine FiniteDefinable.equiv (fun xs => ?_) (pa_definable_ex_pair hPA
    (R := fun xs y z => ¬ R xs y z) h.not).not
  push Not; rfl

end PairQuantifiers

section ExtraPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_ofNat_le_iff {m n : ℕ} : leA A (ofNatA A m) (ofNatA A n) ↔ m ≤ n := by
  constructor
  · intro h
    by_cases heq : ofNatA A m = ofNatA A n
    · exact Nat.le_of_eq (pa_ofNat_inj hPA heq)
    · exact Nat.le_of_lt ((pa_ofNat_lt_iff hPA).mp ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩))
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨ofNatA A d, pa_ofNat_add hPA m d⟩

omit hPA in
theorem pa_le_add_self_right (x y : A) : leA A x (addA A x y) := ⟨y, rfl⟩

theorem pa_le_add_self_left (x y : A) : leA A y (addA A x y) := ⟨x, pa_add_comm hPA y x⟩

theorem pa_le_tri (n : A) : leA A n (triA A n) := by
  refine pa_induction hPA (P := fun z => leA A z (triA A z))
    ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (pa_definableFun1_tri hPA)))
    (pa_zero_le hPA _) ?_ n
  intro m hm
  rw [pa_tri_succ hPA]
  rcases hm with ⟨d, hd⟩
  refine ⟨addA A d m, ?_⟩
  calc addA A (succA A m) (addA A d m)
      = addA A (addA A (succA A m) d) m := (pa_add_assoc hPA _ _ _).symm
    _ = addA A (succA A (addA A m d)) m := by rw [pa_succ_add hPA]
    _ = addA A (succA A (triA A m)) m := by rw [hd]
    _ = addA A (triA A m) (succA A m) := by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]

theorem pa_left_le_cPair (x y : A) : leA A x (cPairA A x y) :=
  ⟨triA A (addA A x y), pa_add_comm hPA x _⟩

theorem pa_right_le_cPair (x y : A) : leA A y (cPairA A x y) := by
  have h1 : leA A y (addA A x y) := pa_le_add_self_left hPA x y
  have h2 : leA A (addA A x y) (triA A (addA A x y)) := pa_le_tri hPA _
  have h3 : leA A (triA A (addA A x y)) (cPairA A x y) := pa_le_add_self_right _ x
  exact pa_le_trans hPA h1 (pa_le_trans hPA h2 h3)

theorem pa_cPair_eq_zero_iff (x y : A) :
    cPairA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · intro h
    have hx := pa_le_antisymm hPA (by rw [← h]; exact pa_left_le_cPair hPA x y) (pa_zero_le hPA x)
    have hy := pa_le_antisymm hPA (by rw [← h]; exact pa_right_le_cPair hPA x y) (pa_zero_le hPA y)
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    simp [cPairA, (basicLaws_of_model hPA).add_zero, pa_tri_zero hPA]

theorem pa_le_mul_self_left (k x : A) (hk : ltA A (zeroA A) k) : leA A x (mulA A k x) := by
  rcases hk with ⟨k', hk'⟩
  have hk_eq : k = succA A k' := by rw [← hk', pa_zero_add hPA]
  rw [hk_eq, pa_succ_mul hPA]
  exact pa_le_add_self_left hPA _ _

end ExtraPA

/-! ### Cantor pairing with the second coordinate added to the triangular number -/

section PairC

/-- Cantor pairing given by `tri (x + y) + y`. -/
noncomputable def pairC (A : Type*) [L_arith.Structure A] (x y : A) : A :=
  cPairA A y x

/-- Cantor unpairing inverse to `pairC`. -/
noncomputable def unpairC (A : Type*) [L_arith.Structure A] (z : A) : A × A :=
  (cSndA A z, cFstA A z)

noncomputable def fstC (A : Type*) [L_arith.Structure A] (z : A) : A := (unpairC A z).1
noncomputable def sndC (A : Type*) [L_arith.Structure A] (z : A) : A := (unpairC A z).2

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun2_pairC : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (pairC A) (arguments 0) (arguments 1)) :=
  FiniteDefinableFunction.reindex ![1, 0] (pa_definableFun2_cPair hPA)

theorem pa_definableFun1_fstC : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fstC A) (arguments 0)) :=
  pa_definableFun1_cSnd hPA

theorem pa_definableFun1_sndC : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (sndC A) (arguments 0)) :=
  pa_definableFun1_cFst hPA

theorem pa_unpairC_pairC (x y : A) : unpairC A (pairC A x y) = (x, y) := by
  simp only [unpairC, pairC, cSndA, cFstA, pa_cUnpair_cPair hPA]

theorem pa_fstC_pairC (x y : A) : fstC A (pairC A x y) = x :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).1

theorem pa_sndC_pairC (x y : A) : sndC A (pairC A x y) = y :=
  (Prod.ext_iff.mp (pa_unpairC_pairC hPA x y)).2

theorem pa_pairC_unpairC (z : A) : pairC A (fstC A z) (sndC A z) = z :=
  pa_cPair_cUnpair hPA z

theorem pa_left_le_pairC (x y : A) : leA A x (pairC A x y) :=
  pa_right_le_cPair hPA y x

theorem pa_right_le_pairC (x y : A) : leA A y (pairC A x y) :=
  pa_left_le_cPair hPA y x

theorem pa_fstC_le (z : A) : leA A (fstC A z) z :=
  pa_cSnd_le hPA z

theorem pa_sndC_le (z : A) : leA A (sndC A z) z :=
  pa_cFst_le hPA z

end PairC

end OpenTuring.Arithmetic.Model
