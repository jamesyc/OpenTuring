/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Algebra

/-! Euclidean division in PA models. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-- Relational specification of Euclidean division `a = b * q + r ∧ r < b` (with `q = 0, r = a` for
`b = 0`). -/
def divModSpec (A : Type*) [L_arith.Structure A] (a b q r : A) : Prop :=
  (b = zeroA A ∧ q = zeroA A ∧ r = a) ∨
  (b ≠ zeroA A ∧ a = addA A (mulA A b q) r ∧ ltA A r b)

section DivModPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_one_le_of_ne_zero {x : A} (hx : x ≠ zeroA A) : leA A (ofNatA A 1) x := by
  rcases pa_cases hPA x with rfl | ⟨u, rfl⟩
  · exact False.elim (hx rfl)
  · exact ⟨u, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]⟩

theorem pa_le_mul_of_ne_zero {x y : A} (hy : y ≠ zeroA A) : leA A x (mulA A y x) := by
  have h1 := pa_one_le_of_ne_zero hPA hy
  have h2 := pa_le_mul_right hPA x h1
  rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA] at h2
  exact h2

theorem pa_divMod_exists (a b : A) : ∃ q r : A, divModSpec A a b q r := by
  classical
  by_cases hb : b = zeroA A
  · exact ⟨zeroA A, a, Or.inl ⟨hb, rfl, rfl⟩⟩
  · let P : A → Prop := fun q => ltA A a (mulA A b (succA A q))
    have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0)) :=
      (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.const a) ((FiniteDefinableFunction.comp ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const b) (FiniteDefinableFunction.proj 0))) definable_succ)))
    have hex : ∃ q : A, P q := by
      refine ⟨a, ?_⟩
      have h1 : ltA A a (succA A a) := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
      have h2 : leA A (succA A a) (mulA A b (succA A a)) := pa_le_mul_of_ne_zero hPA hb
      rcases (pa_lt_iff_le_and_ne hPA).mp h1 with ⟨hle, hne⟩
      have hle' := pa_le_trans hPA hle h2
      refine (pa_lt_iff_le_and_ne hPA).mpr ⟨hle', fun heq => hne ?_⟩
      rw [← heq] at h2; exact pa_le_antisymm hPA hle h2
    rcases pa_least_number hPA hP hex with ⟨q, hq, hmin⟩
    have hle : leA A (mulA A b q) a := by
      rcases pa_cases hPA q with rfl | ⟨q₀, rfl⟩
      · rw [(basicLaws_of_model hPA).mul_zero]; exact pa_zero_le hPA a
      · have hnot : ¬ ltA A a (mulA A b (succA A q₀)) :=
          hmin q₀ ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
        rcases pa_le_total hPA (mulA A b (succA A q₀)) a with hle' | hlt'
        · exact hle'
        · by_cases heq : a = mulA A b (succA A q₀)
          · exact heq ▸ pa_le_refl hPA _
          · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt', heq⟩))
    rcases hle with ⟨r, hr⟩
    refine ⟨q, r, Or.inr ⟨hb, hr.symm, ?_⟩⟩
    dsimp only [P] at hq; rw [← hr, (basicLaws_of_model hPA).mul_succ] at hq
    rcases hq with ⟨w, hw⟩
    rw [pa_add_assoc hPA] at hw
    have hw' := pa_add_left_cancel hPA hw
    exact ⟨w, hw'⟩

theorem pa_divMod_uniq {a b q₁ r₁ q₂ r₂ : A}
    (h1 : divModSpec A a b q₁ r₁) (h2 : divModSpec A a b q₂ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hlt_contra : ∀ {x₁ y₁ x₂ y₂ : A},
      a = addA A (mulA A b x₁) y₁ → ltA A y₁ b →
      a = addA A (mulA A b x₂) y₂ → ltA A x₁ x₂ → False := by
    intro x₁ y₁ x₂ y₂ he1 hy1 he2 ⟨d, hd⟩
    have hle1 : leA A (succA A x₁) x₂ :=
      ⟨d, by rw [← hd, (basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]⟩
    have hmul : leA A (mulA A b (succA A x₁)) (mulA A b x₂) := by
      rw [pa_mul_comm hPA b (succA A x₁), pa_mul_comm hPA b x₂]
      exact pa_le_mul_right hPA b hle1
    have hlt1 : ltA A a (mulA A b (succA A x₁)) := by
      rcases hy1 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [he1, (basicLaws_of_model hPA).mul_succ, pa_add_assoc hPA, hw]
    have hle2 : leA A (mulA A b x₂) a := ⟨y₂, he2.symm⟩
    have hself : ltA A a a :=
      pa_lt_of_lt_of_le hPA hlt1 (pa_le_trans hPA hmul hle2)
    exact pa_lt_irrefl hPA a hself
  rcases h1 with ⟨hb, rfl, rfl⟩ | ⟨hb, heq1, hr1⟩
  · rcases h2 with ⟨_, rfl, rfl⟩ | ⟨hb2, _⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hb2 hb)
  · rcases h2 with ⟨hb2, _⟩ | ⟨_, heq2, hr2⟩
    · exact False.elim (hb hb2)
    · have hq : q₁ = q₂ := by
        rcases pa_lt_trichotomy hPA q₁ q₂ with hlt | rfl | hgt
        · exact False.elim (hlt_contra heq1 hr1 heq2 hlt)
        · rfl
        · exact False.elim (hlt_contra heq2 hr2 heq1 hgt)
      subst hq
      have hr : addA A (mulA A b q₁) r₁ = addA A (mulA A b q₁) r₂ := heq1.symm.trans heq2
      exact ⟨rfl, pa_add_left_cancel hPA hr⟩

end DivModPA

section ClassicalOps

open Classical in
/-- Truncated Euclidean quotient in any `L_arith`-structure (`0` when `b = 0`). -/
noncomputable def divA (A : Type*) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A, divModSpec A a b q r then Classical.choose h else zeroA A

open Classical in
/-- Truncated Euclidean remainder in any `L_arith`-structure (`a` when `b = 0`). -/
noncomputable def modA (A : Type*) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A,
    divModSpec A a b q r then Classical.choose (Classical.choose_spec h) else zeroA A

open Classical in
/-- Truncated subtraction in any `L_arith`-structure (`a - b`, or `0` if `a < b`). -/
noncomputable def subA (A : Type*) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ d : A, addA A b d = a then Classical.choose h else zeroA A

end ClassicalOps

/-- Divisibility relation `d ∣ x` in any `L_arith`-structure. -/
def dvdA (A : Type*) [L_arith.Structure A] (d x : A) : Prop :=
  ∃ q : A, mulA A d q = x

/-- Coprimality `gcd(x, y) = 1` in any `L_arith`-structure. -/
def coprimeA (A : Type*) [L_arith.Structure A] (x y : A) : Prop :=
  ∀ d : A, dvdA A d x → dvdA A d y → d = ofNatA A 1

section DivModOps

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_divModSpec_div_mod (a b : A) : divModSpec A a b (divA A a b) (modA A a b) := by
  have hex : ∃ q r : A, divModSpec A a b q r := pa_divMod_exists hPA a b
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  simpa only [divA, modA, dite_eq_left hex] using hspec

theorem pa_divMod_of_spec {a b q r : A} (h : divModSpec A a b q r) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_uniq hPA (pa_divModSpec_div_mod hPA a b) h

theorem pa_div_zero (a : A) : divA A a (zeroA A) = zeroA A :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).1

theorem pa_mod_zero (a : A) : modA A a (zeroA A) = a :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).2

theorem pa_div_add_mod (a b : A) (hb : b ≠ zeroA A) :
    a = addA A (mulA A b (divA A a b)) (modA A a b) := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, heq, _⟩
  · exact False.elim (hb hb0)
  · exact heq

theorem pa_mod_lt (a b : A) (hb : b ≠ zeroA A) : ltA A (modA A a b) b := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, _, hlt⟩
  · exact False.elim (hb hb0)
  · exact hlt

theorem pa_div_mul_cancel_left {q b : A} (hb : b ≠ zeroA A) :
    divA A (mulA A b q) b = q :=
  (pa_divMod_of_spec hPA (Or.inr ⟨hb, ((basicLaws_of_model hPA).add_zero _).symm,
    (by
      rcases pa_cases hPA b with rfl | ⟨b', rfl⟩
      · exact False.elim (hb rfl)
      · exact ⟨b', pa_zero_add hPA _⟩)⟩)).1

theorem pa_div_eq_of_eq_mul_add {a b q r : A} (hb : b ≠ zeroA A)
    (heq : a = addA A (mulA A b q) r) (hr : ltA A r b) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, hr⟩)

theorem pa_mod_le (a b : A) : leA A (modA A a b) a := by
  by_cases hb : b = zeroA A
  · subst hb; rw [pa_mod_zero hPA]; exact pa_le_refl hPA a
  · exact ⟨mulA A b (divA A a b), by rw [pa_add_comm hPA, ← pa_div_add_mod hPA a b hb]⟩

omit hPA in theorem pa_add_sub_of_le {a b : A} (h : leA A b a) : addA A b (subA A a b) = a := by
  have hex : ∃ d : A, addA A b d = a := h
  simpa only [subA, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_sub_eq_of_add_eq {a b d : A} (h : addA A b d = a) : subA A a b = d := by
  have h1 := pa_add_sub_of_le ⟨d, h⟩
  exact pa_add_left_cancel hPA (h1.trans h.symm)


/-- Subtracting one from a successor recovers its predecessor. -/
theorem pa_sub_succ_one (w : A) : subA A (succA A w) (ofNatA A 1) = w := by
  exact pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA, pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero])


theorem pa_sub_add_cancel (a b : A) : subA A (addA A a b) a = b :=
  pa_sub_eq_of_add_eq hPA rfl

theorem pa_sub_lt_self {a b : A} (hba : leA A b a) (hb0 : ltA A (zeroA A) b) :
    ltA A (subA A a b) a := by
  rcases hb0 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have h1 : succA A u = b := by rw [← hu, pa_zero_add hPA]
  rw [h1, pa_add_comm hPA]
  exact pa_add_sub_of_le hba

theorem pa_dvd_refl (x : A) :
    dvdA A x x := ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).mul_succ,
    (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]⟩

theorem pa_dvd_trans {x y z : A} (h1 : dvdA A x y) (h2 : dvdA A y z) : dvdA A x z := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨mulA A q1 q2, (pa_mul_assoc hPA x q1 q2).symm⟩

theorem pa_dvd_mul_left (d x y : A) (h : dvdA A d x) : dvdA A d (mulA A x y) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨mulA A q y, (pa_mul_assoc hPA d q y).symm⟩

theorem pa_dvd_mul_right (d x y : A) (h : dvdA A d y) : dvdA A d (mulA A x y) := by
  rw [pa_mul_comm hPA]
  exact pa_dvd_mul_left hPA d y x h

theorem pa_dvd_add_cancel {d x y : A} (hx : dvdA A d x) (hxy : dvdA A d (addA A x y)) :
    dvdA A d y := by
  by_cases hd : d = zeroA A
  · subst hd
    rcases hx with ⟨q1, hq1⟩; rw [pa_zero_mul hPA] at hq1
    rcases hxy with ⟨q2, hq2⟩; rw [pa_zero_mul hPA] at hq2
    rw [← hq1, pa_zero_add hPA] at hq2
    exact ⟨zeroA A, by rw [pa_zero_mul hPA, hq2]⟩
  · rcases hx with ⟨q1, rfl⟩
    rcases hxy with ⟨q2, hq2⟩
    have hle : leA A q1 q2 := by
      rcases pa_le_total hPA q1 q2 with h | h
      · exact h
      · rcases h with ⟨e, he⟩
        rw [← he, pa_mul_add hPA, pa_add_assoc hPA] at hq2
        have h0 := pa_add_left_cancel hPA (hq2.symm.trans ((basicLaws_of_model hPA).add_zero _).symm)
        have he0 := (pa_add_eq_zero_iff hPA).mp h0
        have heq0 : mulA A d e = zeroA A := he0.1
        rcases (pa_mul_eq_zero_iff hPA).mp heq0 with hdz | hez
        · exact False.elim (hd hdz)
        · subst hez; rw [(basicLaws_of_model hPA).add_zero] at he; rw [he]; exact pa_le_refl hPA _
    rcases hle with ⟨k, rfl⟩
    rw [pa_mul_add hPA] at hq2
    exact ⟨k, pa_add_left_cancel hPA hq2⟩

theorem pa_dvd_one_iff {d : A} : dvdA A d (ofNatA A 1) ↔ d = ofNatA A 1 := by
  constructor
  · rintro ⟨q, hq⟩
    rcases pa_cases hPA d with rfl | ⟨d0, rfl⟩
    · rw [pa_zero_mul hPA] at hq; exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ hq.symm)
    · rcases pa_cases hPA q with rfl | ⟨q0, rfl⟩
      · rw [(basicLaws_of_model hPA).mul_zero] at hq; exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ hq.symm)
      · rw [(basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).add_succ] at hq
        have h0 := (basicLaws_of_model hPA).succ_inj hq
        have h0' := (pa_add_eq_zero_iff hPA).mp h0
        rw [h0'.2]; rfl
  · rintro rfl; exact pa_dvd_refl hPA _

theorem pa_mod_eq_of_lt {a b : A} (h : ltA A a b) : modA A a b = a := by
  have hb : b ≠ zeroA A := fun hb0 => pa_not_lt_zero hPA a (hb0 ▸ h)
  exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, by rw [(basicLaws_of_model hPA).mul_zero, pa_zero_add hPA], h⟩)).2

theorem pa_mod_add_mul_right (a k b : A) : modA A (addA A a (mulA A k b)) b = modA A a b := by
  by_cases hb : b = zeroA A
  · subst hb; simp [pa_mod_zero hPA, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).add_zero]
  · have hspec := pa_div_add_mod hPA a b hb
    have hlt := pa_mod_lt hPA a b hb
    refine (pa_divMod_of_spec hPA (q := addA A (divA A a b) k) (r := modA A a b) (Or.inr ⟨hb, ?_,
      hlt⟩)).2
    calc addA A a (mulA A k b)
        = addA A (addA A (mulA A b (divA A a b)) (modA A a b)) (mulA A b k) := by
            rw [← hspec, pa_mul_comm hPA k b]
      _ = addA A (addA A (mulA A b (divA A a b)) (mulA A b k)) (modA A a b) := by
            rw [pa_add_assoc hPA, pa_add_comm hPA (modA A a b), ← pa_add_assoc hPA]
      _ = addA A (mulA A b (addA A (divA A a b) k)) (modA A a b) := by
            rw [pa_mul_add hPA]

theorem pa_definableFun2_div : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (divA A) (arguments 0) (arguments 1)) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = q)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) tZero
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 2)) (bvarA 3)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 3) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, ?_⟩
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
  intro a b q
  simp [φZero, φPos, Fin.init_def, Fin.append_right_nil (hv := rfl), snoc_apply']
  constructor
  · intro hq
    subst hq
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, hq0, _⟩ | ⟨hb, heq, r, hr⟩
    · left; exact ⟨hb, hq0⟩
    · right; exact ⟨hb, modA A a b, heq, r, hr⟩
  · rintro (⟨hb, hq0⟩ | ⟨hb, r, heq, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, hq0, rfl⟩)).1
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).1

theorem pa_definableFun2_mod : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (modA A) (arguments 0) (arguments 1)) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = r)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) (bvarA 0)
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 3)) (bvarA 2)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 2) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, ?_⟩
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
  intro a b r
  simp [φZero, φPos, Fin.init_def, Fin.append_right_nil (hv := rfl), snoc_apply']
  constructor
  · intro hr
    subst hr
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, _, hr0⟩ | ⟨hb, heq, w, hw⟩
    · left; exact ⟨hb, hr0⟩
    · right; exact ⟨hb, ⟨divA A a b, heq⟩, w, hw⟩
  · rintro (⟨hb, hr0⟩ | ⟨hb, ⟨q, heq⟩, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, rfl, hr0⟩)).2
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).2

theorem pa_definableFun2_sub : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (subA A) (arguments 0) (arguments 1)) := by
  -- Vars: 0 = a, 1 = b, 2 = d
  let φ : L_arith.BoundedFormula Empty 3 :=
    (eqFA (tAdd (bvarA 1) (bvarA 2)) (bvarA 0)) ⊔
    ((BoundedFormula.ex (eqFA (tAdd (bvarA 1) (bvarA 3)) (bvarA 0))).not ⊓ eqFA (bvarA 2) tZero)
  refine ⟨0, Fin.elim0, φ, ?_⟩
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
  intro a b d
  simp [φ, Fin.init_def, Fin.append_right_nil (hv := rfl), snoc_apply']
  constructor
  · intro hd
    subst hd
    by_cases hex : ∃ w : A, addA A b w = a
    · left; exact pa_add_sub_of_le hex
    · right; refine ⟨not_exists.mp hex, ?_⟩; simp [subA, dite_eq_right hex]
  · rintro (heq | ⟨hno, hd0⟩)
    · exact pa_sub_eq_of_add_eq hPA heq
    · rw [subA, dite_eq_right (not_exists.mpr hno), hd0]
      rfl

omit hPA in theorem pa_definable2_dvd :
    FiniteDefinable L_arith A (fun xs : Fin 2 → A => dvdA A (xs 0) (xs 1)) := by
  refine ⟨0, Fin.elim0, .ex (eqFA (tMul (bvarA 0) (bvarA 2)) (bvarA 1)), ?_⟩
  intro xs
  simp [dvdA, snoc_apply']

end DivModOps

end OpenTuring.Arithmetic.Model
