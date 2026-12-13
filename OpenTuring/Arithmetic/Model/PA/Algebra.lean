/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Induction

/-! Algebra, ordering, and least-number principles derived from PA. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-! ## Elementary `PA` Algebra, Ordering, and Least-Number Principle -/

section PAAlgebra

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_zero_add (x : A) : addA A (zeroA A) x = x := by
  refine pa_induction hPA (P := fun z => addA A (zeroA A) z = z)
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.proj 0))) (FiniteDefinableFunction.proj 0)))
    ((basicLaws_of_model hPA).add_zero (zeroA A)) ?_ x
  intro y hy
  rw [(basicLaws_of_model hPA).add_succ, hy]

theorem pa_succ_add (x y : A) : addA A (succA A x) y = succA A (addA A x y) := by
  refine pa_induction hPA (P := fun z => addA A (succA A x) z = succA A (addA A x z))
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const (succA A x)) (FiniteDefinableFunction.proj 0))) (definable_succ.comp ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))))))
    (by rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]) ?_ y
  intro z hz
  rw [(basicLaws_of_model hPA).add_succ, hz, (basicLaws_of_model hPA).add_succ]

theorem pa_add_comm (x y : A) : addA A x y = addA A y x := by
  refine pa_induction hPA (P := fun z => addA A z y = addA A y z)
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const y))) ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0)))))
    (by rw [pa_zero_add hPA, (basicLaws_of_model hPA).add_zero]) ?_ x
  intro z hz
  rw [pa_succ_add hPA, hz, (basicLaws_of_model hPA).add_succ]

theorem pa_add_assoc (x y z : A) : addA A (addA A x y) z = addA A x (addA A y z) := by
  refine pa_induction hPA (P := fun w => addA A (addA A x y) w = addA A x (addA A y w))
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const (addA A x y)) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.comp ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0)))))))
    (by rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]) ?_ z
  intro w hw
  rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, hw]

theorem pa_add_right_cancel {x y z : A} (h : addA A x z = addA A y z) : x = y := by
  have hmain : ∀ w : A, addA A x w = addA A y w → x = y := by
    refine pa_induction hPA (P := fun w => addA A x w = addA A y w → x = y)
      (((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0))))).imp
        (FiniteDefinable.const (x = y)))
      (fun h0 => by rwa [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero] at h0) ?_
    intro w ih hw
    rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ] at hw
    exact ih ((basicLaws_of_model hPA).succ_inj hw)
  exact hmain z h

theorem pa_add_left_cancel {x y z : A} (h : addA A x y = addA A x z) : y = z := by
  rw [pa_add_comm hPA x y, pa_add_comm hPA x z] at h
  exact pa_add_right_cancel hPA h

theorem pa_add_eq_zero_iff {x y : A} : addA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · have hcases : ∀ w : A, w = zeroA A ∨ ∃ u : A, w = succA A u := by
      refine pa_induction hPA (P := fun w => w = zeroA A ∨ ∃ u : A, w = succA A u)
        (((FiniteDefinableFunction.eq (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const _))).or
          (FiniteDefinable.ex
            ((FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![0] (FiniteDefinableFunction.proj 0)) (FiniteDefinableFunction.reindex ![1] definable_succ)))))
        (Or.inl rfl) (fun w _ => Or.inr ⟨w, rfl⟩)
    intro hsum
    rcases hcases y with rfl | ⟨u, rfl⟩
    · rw [(basicLaws_of_model hPA).add_zero] at hsum; exact ⟨hsum, rfl⟩
    · rw [(basicLaws_of_model hPA).add_succ] at hsum; exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ hsum)
  · rintro ⟨rfl, rfl⟩; exact (basicLaws_of_model hPA).add_zero (zeroA A)

theorem pa_cases (x : A) : x = zeroA A ∨ ∃ y : A, x = succA A y := by
  refine pa_induction hPA (P := fun w => w = zeroA A ∨ ∃ u : A, w = succA A u)
    (((FiniteDefinableFunction.eq (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const _))).or
      (FiniteDefinable.ex
        ((FiniteDefinableFunction.eq (FiniteDefinableFunction.reindex ![0] (FiniteDefinableFunction.proj 0)) (FiniteDefinableFunction.reindex ![1] definable_succ)))))
    (Or.inl rfl) (fun y _ => Or.inr ⟨y, rfl⟩) x

theorem pa_zero_mul (x : A) : mulA A (zeroA A) x = zeroA A := by
  refine pa_induction hPA (P := fun z => mulA A (zeroA A) z = zeroA A)
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (zeroA A)) (FiniteDefinableFunction.proj 0))) (FiniteDefinableFunction.const _)))
    ((basicLaws_of_model hPA).mul_zero (zeroA A)) ?_ x
  intro y hy
  rw [(basicLaws_of_model hPA).mul_succ, hy, (basicLaws_of_model hPA).add_zero]

theorem pa_succ_mul (x y : A) : mulA A (succA A x) y = addA A (mulA A x y) y := by
  refine pa_induction hPA (P := fun z => mulA A (succA A x) z = addA A (mulA A x z) z)
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (succA A x)) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_add ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))) (FiniteDefinableFunction.proj 0)))))
    (by rw [(basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).add_zero]) ?_ y
  intro z hz
  rw [(basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_succ, hz, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ,
    pa_add_assoc hPA, pa_add_assoc hPA, pa_add_comm hPA z x]

theorem pa_mul_comm (x y : A) : mulA A x y = mulA A y x := by
  refine pa_induction hPA (P := fun z => mulA A z y = mulA A y z)
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const y))) ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0)))))
    (by rw [pa_zero_mul hPA, (basicLaws_of_model hPA).mul_zero]) ?_ x
  intro z hz
  rw [pa_succ_mul hPA, hz, (basicLaws_of_model hPA).mul_succ]

theorem pa_mul_add (x y z : A) : mulA A x (addA A y z) = addA A (mulA A x y) (mulA A x z) := by
  refine pa_induction hPA (P := fun w => mulA A x (addA A y w) = addA A (mulA A x y) (mulA A x w))
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.comp ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0))))) ((FiniteDefinableFunction.comp ((FiniteDefinableFunction.app₂ definable_add (FiniteDefinableFunction.const (mulA A x y)) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0)))))))
    (by rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).add_zero]) ?_ z
  intro w hw
  rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).mul_succ, hw, (basicLaws_of_model hPA).mul_succ, pa_add_assoc hPA]

theorem pa_add_mul (x y z : A) : mulA A (addA A x y) z = addA A (mulA A x z) (mulA A y z) := by
  rw [pa_mul_comm hPA, pa_mul_add hPA, pa_mul_comm hPA x z, pa_mul_comm hPA y z]

theorem pa_mul_assoc (x y z : A) : mulA A (mulA A x y) z = mulA A x (mulA A y z) := by
  refine pa_induction hPA (P := fun w => mulA A (mulA A x y) w = mulA A x (mulA A y w))
    ((FiniteDefinableFunction.eq ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const (mulA A x y)) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.comp ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const x) (FiniteDefinableFunction.proj 0))) ((FiniteDefinableFunction.app₂ definable_mul (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0)))))))
    (by rw [(basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).mul_zero, (basicLaws_of_model hPA).mul_zero]) ?_ z
  intro w hw
  rw [(basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_succ, pa_mul_add hPA, hw]

theorem pa_mul_eq_zero_iff {x y : A} : mulA A x y = zeroA A ↔ x = zeroA A ∨ y = zeroA A := by
  constructor
  · intro h
    rcases pa_cases hPA y with rfl | ⟨u, rfl⟩
    · exact Or.inr rfl
    · rw [(basicLaws_of_model hPA).mul_succ] at h
      exact Or.inl ((pa_add_eq_zero_iff hPA).mp h).2
  · rintro (rfl | rfl)
    · exact pa_zero_mul hPA y
    · exact (basicLaws_of_model hPA).mul_zero x

/-! ### Order Properties (`leA`, `ltA`), Strong Induction, and Least-Number Principle -/

theorem pa_le_refl (x : A) : leA A x x := ⟨zeroA A, (basicLaws_of_model hPA).add_zero x⟩
theorem pa_zero_le (x : A) : leA A (zeroA A) x := ⟨x, pa_zero_add hPA x⟩

theorem pa_le_trans {x y z : A} (h1 : leA A x y) (h2 : leA A y z) : leA A x z := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, (pa_add_assoc hPA x a b).symm⟩

theorem pa_le_antisymm {x y : A} (h1 : leA A x y) (h2 : leA A y x) : x = y := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, hb⟩
  rw [pa_add_assoc hPA] at hb
  have h0 : addA A x (addA A a b) = addA A x (zeroA A) := hb.trans ((basicLaws_of_model hPA).add_zero x).symm
  have hab := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
  rw [hab.1, (basicLaws_of_model hPA).add_zero]

theorem pa_lt_iff_le_and_ne {x y : A} : ltA A x y ↔ leA A x y ∧ x ≠ y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨succA A z, rfl⟩, fun h => ?_⟩
    have h0 : addA A x (succA A z) = addA A x (zeroA A) := h.symm.trans ((basicLaws_of_model hPA).add_zero x).symm
    exact (basicLaws_of_model hPA).succ_ne_zero z (pa_add_left_cancel hPA h0)
  · rintro ⟨⟨z, rfl⟩, hne⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · exact False.elim (hne ((basicLaws_of_model hPA).add_zero x).symm)
    · exact ⟨u, rfl⟩

theorem pa_lt_succ_iff_le {x y : A} : ltA A x (succA A y) ↔ leA A x y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [(basicLaws_of_model hPA).add_succ] at hz
    exact ⟨z, (basicLaws_of_model hPA).succ_inj hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (basicLaws_of_model hPA).add_succ x z⟩

theorem pa_le_succ_iff_le_or_eq {x y : A} : leA A x (succA A y) ↔ leA A x y ∨ x = succA A y := by
  constructor
  · rintro ⟨z, hz⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · rw [(basicLaws_of_model hPA).add_zero] at hz; exact Or.inr hz
    · rw [(basicLaws_of_model hPA).add_succ] at hz; exact Or.inl ⟨u, (basicLaws_of_model hPA).succ_inj hz⟩
  · rintro (⟨z, rfl⟩ | rfl)
    · exact ⟨succA A z, (basicLaws_of_model hPA).add_succ x z⟩
    · exact pa_le_refl hPA _

theorem pa_not_lt_zero (x : A) : ¬ ltA A x (zeroA A) := by
  rintro ⟨z, hz⟩
  rw [(basicLaws_of_model hPA).add_succ] at hz
  exact (basicLaws_of_model hPA).succ_ne_zero _ hz

theorem pa_lt_of_lt_of_le {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

theorem pa_lt_of_le_of_lt {x y z : A} (h1 : leA A x y) (h2 : ltA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, ← (basicLaws_of_model hPA).add_succ]⟩

theorem pa_lt_trans {x y z : A} (h1 : ltA A x y) (h2 : ltA A y z) : ltA A x z := by
  rw [pa_lt_iff_le_and_ne hPA] at h1 h2 ⊢
  refine ⟨pa_le_trans hPA h1.1 h2.1, fun heq => h1.2 ?_⟩
  subst heq
  exact pa_le_antisymm hPA h1.1 h2.1

theorem pa_lt_irrefl (x : A) : ¬ ltA A x x := fun h =>
  ((pa_lt_iff_le_and_ne hPA).mp h).2 rfl

theorem pa_le_total (x y : A) : leA A x y ∨ leA A y x := by
  refine pa_induction hPA (P := fun z => leA A z y ∨ leA A y z)
    (((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (FiniteDefinableFunction.const y))).or
      ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.const y) (FiniteDefinableFunction.proj 0))))
    (Or.inl (pa_zero_le hPA y)) ?_ x
  rintro z (⟨a, rfl⟩ | hle)
  · rcases pa_cases hPA a with rfl | ⟨u, rfl⟩
    · rw [(basicLaws_of_model hPA).add_zero]; exact Or.inr ⟨succA A (zeroA A), ((basicLaws_of_model hPA).add_succ z (zeroA A)).trans
        (by rw [(basicLaws_of_model hPA).add_zero])⟩
    · exact Or.inl ⟨u, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
  · exact Or.inr (pa_le_trans hPA hle ⟨succA A (zeroA A), by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩)

theorem pa_lt_trichotomy (x y : A) : ltA A x y ∨ x = y ∨ ltA A y x := by
  rcases pa_le_total hPA x y with h1 | h2
  · by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨h1, heq⟩)
  · by_cases heq : y = x
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ((pa_lt_iff_le_and_ne hPA).mpr ⟨h2, heq⟩))

theorem pa_lt_add_right {x y : A} (z : A) (h : ltA A x y) : ltA A (addA A x z) (addA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨w, by rw [pa_add_assoc hPA, pa_add_comm hPA z (succA A w), ← pa_add_assoc hPA]⟩

theorem pa_le_mul_right {x y : A} (z : A) (h : leA A x y) : leA A (mulA A x z) (mulA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨mulA A w z, (pa_add_mul hPA x w z).symm⟩

theorem pa_strong_induction {P : A → Prop} (hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0)))
    (hind : ∀ x : A, (∀ y : A, ltA A y x → P y) → P x) : ∀ x : A, P x := by
  let Q : A → Prop := fun b => ∀ y : A, ltA A y b → P y
  have hQ : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (Q) (arguments 0)) :=
    FiniteDefinable.all ((definable_lt.reindex ![1, 0]).imp (FiniteDefinable.reindex ![1] hP))
  have hQall : ∀ b : A, Q b := by
    refine pa_induction hPA hQ (fun y hy => False.elim (pa_not_lt_zero hPA y hy)) ?_
    intro b hb y hy
    have hle : leA A y b := (pa_lt_succ_iff_le hPA).mp hy
    by_cases hyb : y = b
    · subst hyb; exact hind y hb
    · exact hb y ((pa_lt_iff_le_and_ne hPA).mpr ⟨hle, hyb⟩)
  intro x
  exact hind x (hQall x)

theorem pa_least_number {P : A → Prop} (hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0))) (hne : ∃ x : A, P x) :
    ∃ x : A, P x ∧ ∀ y : A, ltA A y x → ¬ P y := by
  by_contra hno
  push Not at hno
  have hnot : ∀ x : A, ¬ P x := by
    refine pa_strong_induction hPA hP.not fun x ih hx => ?_
    rcases hno x hx with ⟨y, hyx, hy⟩
    exact ih y hyx hy
  rcases hne with ⟨x, hx⟩
  exact hnot x hx

omit hPA in theorem pa_ofNat_zero : ofNatA A 0 = zeroA A := rfl
omit hPA in theorem pa_ofNat_succ (n : ℕ) : ofNatA A (n + 1) = succA A (ofNatA A n) := rfl

theorem pa_ofNat_add (m n : ℕ) : addA A (ofNatA A m) (ofNatA A n) = ofNatA A (m + n) := by
  induction n with
  | zero => exact (basicLaws_of_model hPA).add_zero (ofNatA A m)
  | succ n ih => rw [pa_ofNat_succ, (basicLaws_of_model hPA).add_succ, ih]; rfl

theorem pa_ofNat_mul (m n : ℕ) : mulA A (ofNatA A m) (ofNatA A n) = ofNatA A (m * n) := by
  induction n with
  | zero => exact (basicLaws_of_model hPA).mul_zero (ofNatA A m)
  | succ n ih =>
    rw [pa_ofNat_succ, (basicLaws_of_model hPA).mul_succ, ih, pa_ofNat_add hPA, Nat.mul_succ]

theorem pa_ofNat_inj {m n : ℕ} (h : ofNatA A m = ofNatA A n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ h.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim ((basicLaws_of_model hPA).succ_ne_zero _ h)
    | succ k => exact congrArg Nat.succ (ih ((basicLaws_of_model hPA).succ_inj h))

theorem pa_ofNat_lt_iff {m n : ℕ} : ltA A (ofNatA A m) (ofNatA A n) ↔ m < n := by
  constructor
  · intro h
    by_contra hge
    have hle : n ≤ m := Nat.le_of_not_lt hge
    rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    rw [← pa_ofNat_add hPA] at h
    rcases h with ⟨z, hz⟩
    rw [pa_add_assoc hPA] at hz
    have h0 : addA A (ofNatA A n) (addA A (ofNatA A d) (succA A z)) =
        addA A (ofNatA A n) (zeroA A) := hz.trans ((basicLaws_of_model hPA).add_zero _).symm
    have h1 := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
    exact (basicLaws_of_model hPA).succ_ne_zero z h1.2
  · intro hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    refine ⟨ofNatA A d, ?_⟩
    rw [← pa_ofNat_succ, pa_ofNat_add hPA]
    have heq : m + (d + 1) = n := by omega
    rw [heq]

theorem pa_lt_ofNat_cases {x : A} {n : ℕ} (h : ltA A x (ofNatA A n)) :
    ∃ k : ℕ, k < n ∧ x = ofNatA A k := by
  induction n with
  | zero => exact False.elim (pa_not_lt_zero hPA x h)
  | succ n ih =>
    rw [pa_ofNat_succ, pa_lt_succ_iff_le hPA] at h
    by_cases heq : x = ofNatA A n
    · exact ⟨n, Nat.lt_succ_self n, heq⟩
    · rcases ih ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩) with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

end PAAlgebra

end OpenTuring.Arithmetic.Model
