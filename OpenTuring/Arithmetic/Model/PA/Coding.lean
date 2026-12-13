/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Pairing

/-! Gödel β sequence coding in PA models. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-! ### Gödel’s β Function -/

/-- Gödel's `β`-function: `betaA A a b i := modA A a (succA A (mulA A (succA A i) b))`. -/
noncomputable def betaA (A : Type*) [L_arith.Structure A] (a b i : A) : A :=
  modA A a (succA A (mulA A (succA A i) b))

section BetaPA

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Gödel's beta operation composed with definable functions of any finite arity. -/
theorem pa_definable_beta {n : ℕ} {fa fb fi : (Fin n → A) → A}
    (hfa : FiniteDefinableFunction L_arith A fa) (hfb : FiniteDefinableFunction L_arith A fb)
    (hfi : FiniteDefinableFunction L_arith A fi) :
    FiniteDefinableFunction L_arith A (fun xs => betaA A (fa xs) (fb xs) (fi xs)) :=
  (pa_definableFun2_mod hPA).app₂ hfa
    (definable_succ.comp (definable_mul.app₂ (definable_succ.comp hfi) hfb))

/-- Bezout's identity for coprime nonzero elements in `A ⊨ PA` (without subtraction). -/
theorem pa_bezout {u v : A} (hu : u ≠ zeroA A) (hv : v ≠ zeroA A) (hcop : coprimeA A u v) :
    ∃ s t : A, mulA A s u = addA A (mulA A t v) (ofNatA A 1) := by
  -- Predicate `d > 0 ∧ ∃ s t, s*u + d = t*v ∨ t*v + d = s*u`
  let P : A → Prop := fun d => ltA A (zeroA A) d ∧
    ∃ s t : A, addA A (mulA A s u) d = mulA A t v ∨ addA A (mulA A t v) d = mulA A s u
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0)) := by
    -- Vars: ps = ![u, v] (0 = u, 1 = v), 2 = d, 3 = s, 4 = t
    let φst : L_arith.BoundedFormula Empty 5 :=
      eqFA (tAdd (tMul (bvarA 3) (bvarA 0)) (bvarA 2)) (tMul (bvarA 4) (bvarA 1)) ⊔
      eqFA (tAdd (tMul (bvarA 4) (bvarA 1)) (bvarA 2)) (tMul (bvarA 3) (bvarA 0))
    let φd : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 3))) (bvarA 2)) ⊓
      BoundedFormula.ex (BoundedFormula.ex φst)
    refine ⟨2, ![u, v], φd, ?_⟩
    simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
    intro d
    simp only [Fin.cons_zero, Fin.append_right_nil (hv := rfl), Fin.cast_refl, Function.comp_id]
    simp only [φd, φst, eqFA, bvarA, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_var,
      realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr, snoc_apply']
    rfl
  have hu_pos : ltA A (zeroA A) u := by
    rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
    · exact False.elim (hu rfl)
    · exact ⟨u', pa_zero_add hPA _⟩
  have hPu : P u :=
    ⟨hu_pos, ofNatA A 1, zeroA A, Or.inr (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  have hv_pos : ltA A (zeroA A) v := by
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · exact ⟨v', pa_zero_add hPA _⟩
  have hPv : P v :=
    ⟨hv_pos, zeroA A, ofNatA A 1, Or.inl (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  rcases pa_least_number hPA hP ⟨u, hPu⟩ with ⟨d, ⟨hd_pos, s, t, hst⟩, hmin⟩
  have hd0 : d ≠ zeroA A := fun hd0 => pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hd_pos)
  have hd_dvd_left : ∀ {a b s' t' : A},
      (∀ r : A, ltA A r d → ¬ (ltA A (zeroA A) r ∧ ∃ x y : A,
        addA A (mulA A x a) r = mulA A y b ∨ addA A (mulA A y b) r = mulA A x a)) →
      leA A d a →
      (addA A (mulA A s' a) d = mulA A t' b ∨ addA A (mulA A t' b) d = mulA A s' a) →
      dvdA A d a := by
    intro a b s' t' hmin_ab hd_le_a hab
    let q := divA A a d
    let r := modA A a d
    have ha_eq : a = addA A (mulA A d q) r := pa_div_add_mod hPA a d hd0
    have hr_lt : ltA A r d := pa_mod_lt hPA a d hd0
    by_cases hr0 : r = zeroA A
    · refine ⟨q, ?_⟩; rw [ha_eq, hr0, (basicLaws_of_model hPA).add_zero]
    · have hr_pos : ltA A (zeroA A) r := by
        rcases pa_cases hPA r with hr0' | ⟨r', hr'⟩
        · exact False.elim (hr0 hr0')
        · exact ⟨r', by rw [pa_zero_add hPA, hr']⟩
      have hq0 : q ≠ zeroA A := by
        intro hqz
        rw [hqz, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA] at ha_eq
        rw [← ha_eq] at hr_lt
        exact pa_lt_irrefl hPA a (pa_lt_of_lt_of_le hPA hr_lt hd_le_a)
      rcases pa_cases hPA q with hqz | ⟨q', hqs⟩
      · exact False.elim (hq0 hqz)
      · refine False.elim (hmin_ab r hr_lt ⟨hr_pos, ?_⟩)
        rcases hab with heq | heq
        · -- `s'*a + d = t'*b` ⇒ `(q*t')*b + r = (q*s'+1)*a`
          refine ⟨succA A (mulA A q s'), mulA A q t', Or.inr ?_⟩
          calc addA A (mulA A (mulA A q t') b) r
              = addA A (mulA A q (mulA A t' b)) r := by rw [pa_mul_assoc hPA]
            _ = addA A (mulA A q (addA A (mulA A s' a) d)) r := by rw [← heq]
            _ = addA A (addA A (mulA A q (mulA A s' a)) (mulA A q d)) r := by rw [pa_mul_add hPA]
            _ = addA A (mulA A (mulA A q s') a) (addA A (mulA A d q) r) := by
                  rw [pa_add_assoc hPA, pa_mul_assoc hPA, pa_mul_comm hPA q d]
            _ = addA A (mulA A (mulA A q s') a) a := by rw [← ha_eq]
            _ = mulA A (succA A (mulA A q s')) a := (pa_succ_mul hPA _ _).symm
        · -- `t'*b + d = s'*a` ⇒ `s' ≠ 0`, write `q*s' = w + 1` ⇒ `w*a + r = (q*t')*b`
          have hs0 : s' ≠ zeroA A := by
            intro hsz
            rw [hsz, pa_zero_mul hPA] at heq
            have hde := (pa_add_eq_zero_iff hPA).mp heq
            exact hd0 hde.2
          rcases pa_cases hPA s' with hsz | ⟨s₀, hs₀⟩
          · exact False.elim (hs0 hsz)
          · have hqs_ne : mulA A q s' ≠ zeroA A := by
              intro h0
              rcases (pa_mul_eq_zero_iff hPA).mp h0 with hqz | hsz
              · exact hq0 hqz
              · exact hs0 hsz
            rcases pa_cases hPA (mulA A q s') with h0 | ⟨w, hw⟩
            · exact False.elim (hqs_ne h0)
            · refine ⟨w, mulA A q t', Or.inl ?_⟩
              have hmul_eq : mulA A q (addA A (mulA A t' b) d) = mulA A q (mulA A s' a) :=
                congrArg (mulA A q) heq
              rw [pa_mul_add hPA, ← pa_mul_assoc hPA, ← pa_mul_assoc hPA, hw,
                pa_succ_mul hPA] at hmul_eq
              -- `((q*t')*b) + q*d = w*a + a = w*a + (d*q + r)`
              have hmul_eq2 : addA A (mulA A (mulA A q t') b) (mulA A d q) =
                  addA A (addA A (mulA A w a) r) (mulA A d q) := by
                calc addA A (mulA A (mulA A q t') b) (mulA A d q)
                    = addA A (mulA A (mulA A q t') b) (mulA A q d) := by rw [pa_mul_comm hPA d q]
                  _ = addA A (mulA A w a) a := hmul_eq
                  _ = addA A (mulA A w a) (addA A (mulA A d q) r) := by rw [← ha_eq]
                  _ = addA A (addA A (mulA A w a) r) (mulA A d q) := by
                        rw [pa_add_assoc hPA, pa_add_comm hPA (mulA A d q) r, ← pa_add_assoc hPA]
              exact (pa_add_right_cancel hPA hmul_eq2).symm
  have hd_le_u : leA A d u := by
    rcases pa_le_total hPA d u with hle | hlt
    · exact hle
    · by_cases hdu : u = d
      · exact hdu ▸ pa_le_refl hPA _
      · exact False.elim (hmin u ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdu⟩) hPu)
  have hd_le_v : leA A d v := by
    rcases pa_le_total hPA d v with hle | hlt
    · exact hle
    · by_cases hdv : v = d
      · exact hdv ▸ pa_le_refl hPA _
      · exact False.elim (hmin v ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdv⟩) hPv)
  have hdu : dvdA A d u := hd_dvd_left hmin hd_le_u hst
  have hdv : dvdA A d v := by
    refine hd_dvd_left (s' := t) (t' := s)
      (fun r hr ⟨hrp, x, y, hxy⟩ => hmin r hr ⟨hrp, y, x, hxy.symm⟩) hd_le_v ?_
    exact hst.symm
  have hd1 : d = ofNatA A 1 := hcop d hdu hdv
  rw [hd1] at hst
  rcases hst with heq | heq
  · -- `s*u + 1 = t*v` ⇒ produce `s₁*u = t₁*v + 1`
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · rcases pa_cases hPA v' with h0 | ⟨v'', rfl⟩
      · -- `v = 1`
        rw [h0]
        rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
        · exact False.elim (hu rfl)
        · refine ⟨ofNatA A 1, u', ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA,
            (basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      · -- `v = succ (succ v'')` (`v' = succ v''`), and `t ≠ 0` since `t*v = s*u + 1`
        have ht0 : t ≠ zeroA A := by
          intro htz
          rw [htz, pa_zero_mul hPA] at heq
          exact (basicLaws_of_model hPA).succ_ne_zero (mulA A s u)
            (by
              rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero] at heq; exact heq)
        rcases pa_cases hPA t with htz | ⟨t', rfl⟩
        · exact False.elim (ht0 htz)
        · let v' := succA A v''
          have hv1 : mulA A v' (ofNatA A 1) = v' := by
            rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
          refine ⟨mulA A v' s, addA A (mulA A v' t') v'', ?_⟩
          have h1 : addA A (mulA A (mulA A v' s) u) (succA A v') =
              addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
            calc addA A (mulA A (mulA A v' s) u) (succA A v')
                = addA A (mulA A v' (mulA A s u)) (addA A v' (ofNatA A 1)) := by
                    rw [pa_mul_assoc hPA]
                    congr 1
                    rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
              _ = addA A (addA A (mulA A v' (mulA A s u)) v') (ofNatA A 1) := by
                    rw [pa_add_assoc hPA]
              _ = addA A (mulA A v' (addA A (mulA A s u) (ofNatA A 1))) (ofNatA A 1) := by
                    rw [pa_mul_add hPA, hv1]
              _ = addA A (mulA A v' (mulA A (succA A t') (succA A v'))) (ofNatA A 1) := by
                    rw [heq]
              _ = addA A (mulA A (mulA A v' (succA A t')) (succA A v')) (ofNatA A 1) := by
                    rw [← pa_mul_assoc hPA]
              _ = addA A (mulA A (succA A (addA A (mulA A v' t') v'')) (succA A v')) (ofNatA A 1) :=
                by
                    have hmv : mulA A v' (succA A t') = succA A (addA A (mulA A v' t') v'') := by
                      rw [(basicLaws_of_model hPA).mul_succ, show v' = succA A v'' from rfl, (basicLaws_of_model hPA).add_succ]
                    rw [hmv]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (succA A v'))
                (ofNatA A 1) := by
                    rw [pa_succ_mul hPA]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
                    rw [pa_add_assoc hPA, pa_add_comm hPA (succA A v') (ofNatA A 1),
                      ← pa_add_assoc hPA]
          exact pa_add_right_cancel hPA h1
  · exact ⟨s, t, heq.symm⟩

private theorem pa_dvd_lcm_le (n M : A) :
    ∃ B : A, ltA A M B ∧ ∀ d : A, ltA A (zeroA A) d → leA A d n → dvdA A d B := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun k => ∃ B : A, ltA A M B ∧
      ∀ d : A, ltA A (zeroA A) d → leA A d k → dvdA A d B)) (arguments 0)) := by
    -- Vars: ps = ![M] (0 = M), 1 = k, 2 = B, 3 = d
    let φltM : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 3))) (bvarA 2))
    let φposD : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 4))) (bvarA 3))
    let φleDK : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 3) (bvarA 4)) (bvarA 1))
    let φdvdDB : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tMul (bvarA 3) (bvarA 4)) (bvarA 2))
    let φB : L_arith.BoundedFormula Empty 2 :=
      BoundedFormula.ex (φltM ⊓ BoundedFormula.all (φposD ⟹ φleDK ⟹ φdvdDB))
    refine ⟨1, ![M], φB, ?_⟩
    simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.append_right_cons, Fin.cast_refl, Function.comp_id]
    intro k
    simp only [Fin.cons_zero, Fin.append_right_nil (hv := rfl), Fin.cast_refl, Function.comp_id]
    simp only [φB, φltM, φposD, φleDK, φdvdDB, eqFA, bvarA,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul,
      Sum.elim_inr, snoc_apply']
    rfl
  refine pa_induction hPA (P := fun k => ∃ B, ltA A M B ∧ ∀ d, ltA A (zeroA A) d → leA A d k → dvdA A d B) hP ?_ ?_ n
  · refine ⟨succA A M, ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩, fun d hdpos hdle => ?_⟩
    have hd0 : d = zeroA A :=
      pa_le_antisymm hPA hdle (pa_zero_le hPA d)
    exact False.elim (pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hdpos))
  · rintro k ⟨B₀, hMB0, hdvd0⟩
    refine ⟨mulA A B₀ (succA A k), ?_, fun d hdpos hdle => ?_⟩
    · have hle : leA A B₀ (mulA A B₀ (succA A k)) := by
        rw [pa_mul_comm hPA]; exact pa_le_mul_of_ne_zero hPA ((basicLaws_of_model hPA).succ_ne_zero k)
      exact pa_lt_of_lt_of_le hPA hMB0 hle
    · rcases (pa_le_succ_iff_le_or_eq hPA).mp hdle with hdk | rfl
      · exact pa_dvd_mul_left hPA d B₀ (succA A k) (hdvd0 d hdpos hdk)
      · exact ⟨B₀, pa_mul_comm hPA (succA A k) B₀⟩

private theorem pa_coprime_mul_left {u v w : A}
    (hu : u ≠ zeroA A) (hw : w ≠ zeroA A)
    (h1 : coprimeA A u w) (h2 : coprimeA A v w) :
    coprimeA A (mulA A u v) w := by
  intro d hduv hdw
  rcases pa_bezout hPA hu hw h1 with ⟨s, t, hst⟩
  -- `s * (u * v) = (t * v) * w + v`
  have hmul : addA A (mulA A (mulA A t v) w) v = mulA A s (mulA A u v) := by
    calc addA A (mulA A (mulA A t v) w) v
        = addA A (mulA A (mulA A t w) v) (mulA A (ofNatA A 1) v) := by
            rw [pa_mul_assoc hPA t v w, pa_mul_comm hPA v w, ← pa_mul_assoc hPA t w v,
              pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = mulA A (addA A (mulA A t w) (ofNatA A 1)) v := (pa_add_mul hPA _ _ _).symm
      _ = mulA A (mulA A s u) v := by rw [← hst]
      _ = mulA A s (mulA A u v) := pa_mul_assoc hPA s u v
  have hd_left : dvdA A d (mulA A (mulA A t v) w) := pa_dvd_mul_right hPA d _ w hdw
  have hd_right : dvdA A d (mulA A s (mulA A u v)) := pa_dvd_mul_right hPA d s _ hduv
  have hdv : dvdA A d v := pa_dvd_add_cancel hPA hd_left (hmul.symm ▸ hd_right)
  exact h2 d hdv hdw

private theorem pa_crt_step {M m a_old y : A}
    (hM : M ≠ zeroA A) (hm : m ≠ zeroA A) (hym : ltA A y m) (hcop : coprimeA A M m) :
    ∃ a_new : A, modA A a_new M = modA A a_old M ∧ modA A a_new m = y := by
  rcases pa_bezout hPA hM hm hcop with ⟨u₁, v₁, huv1⟩
  have hcop' : coprimeA A m M := fun d hdm hdM => hcop d hdM hdm
  rcases pa_bezout hPA hm hM hcop' with ⟨u₂, v₂, huv2⟩
  let a_new := addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M))
  refine ⟨a_new, ?_, ?_⟩
  · -- mod M
    have heqM : a_new = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A a_old (addA A (mulA A v₂ M) (ofNatA A 1))) (mulA A y (mulA A u₁ M)) := by
              rw [huv2]
        _ = addA A (addA A (mulA A a_old (mulA A v₂ M)) a_old) (mulA A (mulA A y u₁) M) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero,
                pa_zero_add hPA, pa_mul_assoc hPA y u₁ M]
        _ = addA A a_old (addA A (mulA A (mulA A a_old v₂) M) (mulA A (mulA A y u₁) M)) := by
              rw [pa_add_comm hPA (mulA A a_old (mulA A v₂ M)) a_old, pa_add_assoc hPA,
                pa_mul_assoc hPA a_old v₂ M]
        _ = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
              rw [← pa_add_mul hPA]
    rw [heqM, pa_mod_add_mul_right hPA]
  · -- mod m
    have heqm : a_new = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A (mulA A a_old u₂) m) (mulA A y (addA A (mulA A v₁ m) (ofNatA A 1))) := by
              rw [pa_mul_assoc hPA a_old u₂ m, huv1]
        _ = addA A (mulA A (mulA A a_old u₂) m) (addA A (mulA A (mulA A y v₁) m) y) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero,
                pa_zero_add hPA, pa_mul_assoc hPA y v₁ m]
        _ = addA A y (addA A (mulA A (mulA A a_old u₂) m) (mulA A (mulA A y v₁) m)) := by
              rw [pa_add_comm hPA (mulA A (mulA A y v₁) m) y, ← pa_add_assoc hPA,
                pa_add_comm hPA _ y, pa_add_assoc hPA]
        _ = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
              rw [← pa_add_mul hPA]
    rw [heqm, pa_mod_add_mul_right hPA, pa_mod_eq_of_lt hPA hym]

/-- Gödel's `β`-sequence extension lemma inside any `A ⊨ PA`. -/
theorem pa_beta_extend (a b n x : A) :
    ∃ a' b' : A,
      (∀ i : A, ltA A i n → betaA A a' b' i = betaA A a b i) ∧
      betaA A a' b' n = x := by
  classical
  rcases pa_dvd_lcm_le hPA n (addA A a x) with ⟨b', hlt_b', hdvd_b'⟩
  let m : A → A := fun i => succA A (mulA A (succA A i) b')
  let target : A → A := fun i => if ltA A i n then betaA A a b i else x
  have hm_ne : ∀ i : A, m i ≠ zeroA A := fun i => (basicLaws_of_model hPA).succ_ne_zero _
  have htarget_lt : ∀ i : A, leA A i n → ltA A (target i) (m i) := by
    intro i _
    have hb_le_m : leA A b' (m i) := by
      have h1 : leA A b' (mulA A (succA A i) b') :=
        pa_le_mul_of_ne_zero hPA ((basicLaws_of_model hPA).succ_ne_zero i)
      exact pa_le_trans hPA h1 ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]⟩
    have hle_ax : leA A (target i) (addA A a x) := by
      dsimp only [target]
      split_ifs
      · exact pa_le_trans hPA (pa_mod_le hPA _ _) ⟨x, rfl⟩
      · exact ⟨a, pa_add_comm hPA x a⟩
    exact pa_lt_of_lt_of_le hPA (pa_lt_of_lt_of_le hPA
      (by
        rcases hle_ax with ⟨w, hw⟩
        -- `target i ≤ a + x < b'`
        rcases hlt_b' with ⟨u, hu⟩
        refine ⟨addA A w u, ?_⟩
        rw [← hu, ← hw, pa_add_assoc hPA, ← (basicLaws_of_model hPA).add_succ])
      hb_le_m) (pa_le_refl hPA _)
  have hpair_coprime : ∀ i j : A, ltA A i j → leA A j n → coprimeA A (m i) (m j) := by
    intro i j hij hjn d hdi hdj
    rcases hij with ⟨k', hk'⟩
    let k := succA A k'
    have hk_pos : ltA A (zeroA A) k := ⟨k', pa_zero_add hPA _⟩
    have hk_le_n : leA A k n :=
      pa_le_trans hPA ⟨i, by rw [pa_add_comm hPA, hk']⟩ hjn
    have hkb : dvdA A k b' := hdvd_b' k hk_pos hk_le_n
    have hmj_eq : m j = addA A (m i) (mulA A k b') := by
      dsimp only [m, k]
      calc succA A (mulA A (succA A j) b')
          = succA A (mulA A (addA A (succA A i) (succA A k')) b') := by
              rw [← hk', pa_succ_add hPA]
        _ = succA A (addA A (mulA A (succA A i) b') (mulA A (succA A k') b')) := by
              rw [pa_add_mul hPA]
        _ = addA A (succA A (mulA A (succA A i) b')) (mulA A (succA A k') b') := by
              rw [pa_succ_add hPA]
    have hdkb : dvdA A d (mulA A k b') :=
      pa_dvd_add_cancel hPA hdi (hmj_eq ▸ hdj)
    -- `1 + (i+1)*b' = d*q` ⇒ `k + k*(i+1)*b' = k*d*q`, and `d ∣ k*b'`, so `d ∣ k ∣ b'`, hence `d ∣
    -- 1`.
    have hdi' := hdi
    rcases hdi' with ⟨q, hq⟩
    have hmulk : addA A (mulA A (succA A i) (mulA A k b')) k = mulA A d (mulA A q k) := by
      have h1 := congrArg (fun z => mulA A z k) hq
      dsimp only [m] at h1
      rw [pa_mul_assoc hPA d q k, pa_succ_mul hPA,
        pa_mul_assoc hPA (succA A i) b' k, pa_mul_comm hPA b' k] at h1
      exact h1.symm
    have hdk : dvdA A d k :=
      pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) (mulA A k b') hdkb)
        ⟨mulA A q k, hmulk.symm⟩
    have hdb' : dvdA A d b' := pa_dvd_trans hPA hdk hkb
    have hd1 : dvdA A d (ofNatA A 1) := by
      have hm_eq : m i = addA A (mulA A (succA A i) b') (ofNatA A 1) := by
        dsimp only [m]; rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      exact pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) b' hdb') (hm_eq ▸ hdi)
    exact (pa_dvd_one_iff hPA).mp hd1
  -- CRT induction on `k ≤ succ n`
  let P_crt : A → Prop := fun k =>
    leA A k (succA A n) → ∃ M a_k : A, M ≠ zeroA A ∧
      (∀ i : A, ltA A i k → dvdA A (m i) M ∧
        (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧ (i = n → betaA A a_k b' i = x)) ∧
      (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j))
  have hP_crt : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P_crt) (arguments 0)) := by
    have h_m : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (m) (arguments 0)) :=
      (FiniteDefinableFunction.comp definable_succ ((FiniteDefinableFunction.app₂ definable_mul definable_succ (FiniteDefinableFunction.const b'))))
    have h_beta_ab : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fun i => betaA A a b i) (arguments 0)) := pa_definable_beta hPA (.const a) (.const b) (.proj 0)
    -- Helper: given `(k, M, a_k)` packed as `w = cPair k (cPair M a_k)`
    let fk : A → A := cFstA A
    let fM : A → A := fun w => cFstA A (cSndA A w)
    let fak : A → A := fun w => cSndA A (cSndA A w)
    have hfk : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fk) (arguments 0)) := pa_definableFun1_cFst hPA
    have hfM : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fM) (arguments 0)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfak : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fak) (arguments 0)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h_cond1 : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun w =>
        ∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x))) (arguments 0)) := by
      refine FiniteDefinable.all ?_
      have h_lt_k : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun w i => ltA A i (fk w))) (arguments 0) (arguments 1)) :=
        (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.reindex ![0] hfk))
      have h_m_i : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => (fun _ i => m i) (arguments 0) (arguments 1)) := FiniteDefinableFunction.reindex ![1] h_m
      have h_dvd : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun w i => dvdA A (m i) (fM w))) (arguments 0) (arguments 1)) :=
        (FiniteDefinable.app₂ pa_definable2_dvd h_m_i (FiniteDefinableFunction.reindex ![0] hfM))
      have h_beta_ak : FiniteDefinableFunction L_arith A (fun arguments : Fin 2 → A => ((fun w i => betaA A (fak w) b' i)) (arguments 0) (arguments 1)) :=
        (FiniteDefinableFunction.app₂ (pa_definableFun2_mod hPA) (FiniteDefinableFunction.reindex ![0] hfak) h_m_i)
      have h_lt_n : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ i => ltA A i n) (arguments 0) (arguments 1)) :=
        (FiniteDefinable.app₂ definable_lt (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.const n))
      have h_eq_ab : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun w i => betaA A (fak w) b' i = betaA A a b i)) (arguments 0) (arguments 1)) :=
        (FiniteDefinableFunction.eq h_beta_ak (FiniteDefinableFunction.reindex ![1] h_beta_ab))
      have h_eq_n : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ i => i = n) (arguments 0) (arguments 1)) :=
        (FiniteDefinableFunction.eq (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.const n))
      have h_eq_x : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun w i => betaA A (fak w) b' i = x)) (arguments 0) (arguments 1)) :=
        (FiniteDefinableFunction.eq h_beta_ak (FiniteDefinableFunction.const x))
      exact h_lt_k.imp (h_dvd.and ((h_lt_n.imp h_eq_ab).and (h_eq_n.imp h_eq_x)))
    have h_cond2 : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun w =>
        ∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j))) (arguments 0)) := by
      refine FiniteDefinable.all ?_
      refine pa_definable_of_pair hPA ?_
      -- Single variable `u = cPair w j`: `w = cFst u`, `j = cSnd u`
      have h_le1 : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => leA A (fk (cFstA A u)) (cSndA A u))) (arguments 0)) :=
        (FiniteDefinable.app₂ definable_le (hfk.comp (pa_definableFun1_cFst hPA)) (pa_definableFun1_cSnd hPA))
      have h_le2 : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u => leA A (cSndA A u) n)) (arguments 0)) :=
        (FiniteDefinable.app₂ definable_le (pa_definableFun1_cSnd hPA) (FiniteDefinableFunction.const n))
      have h_cop : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun u =>
          ∀ d : A, dvdA A d (fM (cFstA A u)) → dvdA A d (m (cSndA A u)) → d = ofNatA A 1)) (arguments 0)) := by
        refine FiniteDefinable.all ?_
        have h_dvd1 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u d => dvdA A d (fM (cFstA A u)))) (arguments 0) (arguments 1)) :=
          (FiniteDefinable.app₂ pa_definable2_dvd (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.reindex ![0] (hfM.comp (pa_definableFun1_cFst hPA))))
        have h_dvd2 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => ((fun u d => dvdA A d (m (cSndA A u)))) (arguments 0) (arguments 1)) :=
          (FiniteDefinable.app₂ pa_definable2_dvd (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.reindex ![0] (h_m.comp (pa_definableFun1_cSnd hPA))))
        have h_d1 : FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (fun _ d => d = ofNatA A 1) (arguments 0) (arguments 1)) :=
          (FiniteDefinableFunction.eq (FiniteDefinableFunction.proj 1) (FiniteDefinableFunction.const (ofNatA A 1)))
        exact h_dvd1.imp (h_dvd2.imp h_d1)
      exact h_le1.imp (h_le2.imp h_cop)
    have h_body : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun w =>
        fM w ≠ zeroA A ∧
        (∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x)) ∧
        (∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j)))) (arguments 0)) :=
      (((FiniteDefinableFunction.eq hfM (FiniteDefinableFunction.const _))).not).and (h_cond1.and h_cond2)
    have h_ex : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun k => ∃ M a_k : A,
        M ≠ zeroA A ∧
        (∀ i : A, ltA A i k → dvdA A (m i) M ∧
          (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧
          (i = n → betaA A a_k b' i = x)) ∧
        (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j)))) (arguments 0)) :=
      pa_definable_ex_pair hPA h_body
    exact ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const (succA A n)))).imp h_ex
  have hcrt : P_crt (succA A n) := by
    refine pa_induction hPA hP_crt ?_ ?_ (succA A n)
    · intro _
      refine ⟨ofNatA A 1, zeroA A, (basicLaws_of_model hPA).succ_ne_zero _, ?_, ?_⟩
      · intro i hi; exact False.elim (pa_not_lt_zero hPA i hi)
      · intro j _ _ d hd1 _; exact (pa_dvd_one_iff hPA).mp hd1
    · intro k ih hk_le
      have hk_le_pred : leA A k (succA A n) :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]⟩ hk_le
      have hk_le_n : leA A k n := by
        rcases hk_le with ⟨e, he⟩
        refine ⟨e, ?_⟩
        rw [pa_succ_add hPA] at he
        exact (basicLaws_of_model hPA).succ_inj he
      rcases ih hk_le_pred with ⟨M, a_k, hM_ne, h_old, h_cop⟩
      have hcop_k : coprimeA A M (m k) := h_cop k (pa_le_refl hPA k) hk_le_n
      rcases pa_crt_step hPA hM_ne (hm_ne k) (htarget_lt k hk_le_n) hcop_k with ⟨a_new, hmodM,
        hmodm⟩
      refine ⟨mulA A M (m k), a_new, ?_, ?_, ?_⟩
      · intro h0
        rcases (pa_mul_eq_zero_iff hPA).mp h0 with h1 | h2
        · exact hM_ne h1
        · exact hm_ne k h2
      · intro i hi_lt
        rw [pa_lt_succ_iff_le hPA] at hi_lt
        by_cases hik : i = k
        · subst hik
          refine ⟨⟨M, pa_mul_comm hPA (m i) M⟩, ?_, ?_⟩
          · intro hin
            have htar : target i = betaA A a b i := ite_eq_left hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmodm, htar]
          · intro hin
            have hnot : ¬ ltA A i n := by rw [hin]; exact pa_lt_irrefl hPA n
            have htar : target i = x := ite_eq_right hnot
            change modA A a_new (m i) = x
            rw [hmodm, htar]
        · have hi_strict : ltA A i k := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_lt, hik⟩
          rcases h_old i hi_strict with ⟨hdvd_old, h1, h2⟩
          rcases hdvd_old with ⟨q, hq⟩
          have hmod_old : modA A a_new (m i) = modA A a_k (m i) := by
            have ha1 := pa_div_add_mod hPA a_new M hM_ne
            have ha2 := pa_div_add_mod hPA a_k M hM_ne
            rw [← hmodM] at ha2
            have hMq : M = mulA A q (m i) := hq.symm.trans (pa_mul_comm hPA (m i) q)
            have ha_eq : modA A a_new (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv1 :
                a_new = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                have hm1 : mulA A (divA A a_new M) M = mulA A (mulA A (divA A a_new M) q) (m i) :=
                  by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_new = addA A (mulA A M (divA A a_new M)) (modA A a_new M) := ha1
                  _ = addA A (modA A a_new M) (mulA A (divA A a_new M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                        rw [hm1]
              conv_lhs => rw [hdiv1]
              exact pa_mod_add_mul_right hPA _ _ _
            have ha_eq2 : modA A a_k (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv2 : a_k = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) :=
                by
                have hm2 : mulA A (divA A a_k M) M = mulA A (mulA A (divA A a_k M) q) (m i) := by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_k = addA A (mulA A M (divA A a_k M)) (modA A a_new M) := ha2
                  _ = addA A (modA A a_new M) (mulA A (divA A a_k M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) := by
                        rw [hm2]
              conv_lhs => rw [hdiv2]
              exact pa_mod_add_mul_right hPA _ _ _
            exact ha_eq.trans ha_eq2.symm
          refine ⟨pa_dvd_mul_left hPA (m i) M (m k) ⟨q, hq⟩, ?_, ?_⟩
          · intro hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmod_old]; exact h1 hin
          · intro hin
            change modA A a_new (m i) = x
            rw [hmod_old]; exact h2 hin
      · intro j hj_ge hj_le
        rcases hj_ge with ⟨d, hd⟩
        have hk_lt_j : ltA A k j := ⟨d, by rw [← hd, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]⟩
        have hk_le_j : leA A k j := ⟨succA A d, by rw [← hd, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]⟩
        exact pa_coprime_mul_left hPA hM_ne (hm_ne j) (h_cop j hk_le_j hj_le)
          (hpair_coprime k j hk_lt_j hj_le)
  rcases hcrt (pa_le_refl hPA _) with ⟨_, a', _, h_all, _⟩
  refine ⟨a', b', fun i hi => ?_, ?_⟩
  · have hi' : ltA A i (succA A n) := pa_lt_of_lt_of_le hPA hi
      ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
    exact (h_all i hi').2.1 hi
  · have hn' : ltA A n (succA A n) := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
    exact (h_all n hn').2.2 rfl

end BetaPA

end OpenTuring.Arithmetic.Model
