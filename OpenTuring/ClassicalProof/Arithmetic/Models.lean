/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Definability
public import OpenTuring.ClassicalProof.Arithmetic.ModelTheory
public import OpenTuring.Arithmetic.Model.PA.Sequences
public import Mathlib.Tactic.Ring

/-! Arithmetic operations and first-order induction on the nominal carrier of an arithmetic
model. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic

namespace PAM

section Model
variable {M : Type*} [PAStructure M] [PAModel M]

instance : PAModel (PAM M) where
  toOperationLaws := inferInstance
  toFormulaInduction := inferInstance

/-- First-order induction on `PAM M` for any predicate equivalent to a `PAFormula`. -/
private theorem ind_pred {P : PAM M → Prop}
    (hdef : ∃ (x : ℕ) (φ : PAFormula) (v : ℕ → PAM M),
      ∀ a : PAM M, PAFormula.HoldsIn (Function.update v x a) φ ↔ P a)
    (h0 : P 0) (hs : ∀ a : PAM M, P a → P (a + 1)) :
    ∀ a : PAM M, P a := by
  rcases hdef with ⟨x, φ, v, hiff⟩
  intro a
  refine (hiff a).mp (FormulaInduction.ind (admitted := fun _ => True) x φ trivial v ((hiff 0).mpr h0) (fun b hb ↦ ?_) a)
  rw [show PAStructure.succ b = b + 1 from succ_eq_add_one b]
  exact (hiff (b + 1)).mpr (hs b ((hiff b).mp hb))

theorem pam_zero_add (a : PAM M) : 0 + a = a := by
  refine ind_pred (P := fun b : PAM M ↦ 0 + b = b)
    ⟨0, .eq (.add .zero (.var 0)) (.var 0), fun _ ↦ 0, fun b ↦ ?_⟩
    (pam_add_zero 0) (fun b ih ↦ ?_) a
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [← succ_eq_add_one, pam_add_succ, ih]

private theorem pam_succ_add (a b : PAM M) : succ a + b = succ (a + b) := by
  refine ind_pred (P := fun c : PAM M ↦ succ a + c = succ (a + c))
    ⟨0, .eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0))),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_add_succ, ih]

theorem pam_add_comm (a b : PAM M) : a + b = b + a := by
  refine ind_pred (P := fun c : PAM M ↦ a + c = c + a)
    ⟨0, .eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_zero_add]
  · rw [← succ_eq_add_one, pam_add_succ, pam_succ_add, ih]

theorem pam_add_assoc (a b c : PAM M) : a + b + c = a + (b + c) := by
  refine ind_pred (P := fun d : PAM M ↦ a + b + d = a + (b + d))
    ⟨0, .eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_add_succ, pam_add_succ, ih]

theorem pam_zero_mul (a : PAM M) : 0 * a = 0 := by
  refine ind_pred (P := fun b : PAM M ↦ 0 * b = 0)
    ⟨0, .eq (.mul .zero (.var 0)) .zero, fun _ ↦ 0, fun b ↦ ?_⟩
    (pam_mul_zero 0) (fun b ih ↦ ?_) a
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [← succ_eq_add_one, pam_mul_succ, ih, pam_add_zero]

private theorem pam_succ_mul (a b : PAM M) : succ a * b = a * b + b := by
  refine ind_pred (P := fun c : PAM M ↦ succ a * c = a * c + c)
    ⟨0, .eq (.mul (.succ (.var 1)) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_mul_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_mul_succ, ih, succ_eq_add_one a, succ_eq_add_one c]
    calc a * c + c + (a + 1)
      _ = a * c + (c + (a + 1)) := pam_add_assoc _ _ _
      _ = a * c + (a + (c + 1)) := by
          rw [← pam_add_assoc c a 1, pam_add_comm c a, pam_add_assoc a c 1]
      _ = a * c + a + (c + 1) := (pam_add_assoc _ _ _).symm

theorem pam_mul_comm (a b : PAM M) : a * b = b * a := by
  refine ind_pred (P := fun c : PAM M ↦ a * c = c * a)
    ⟨0, .eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ ?_ (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_zero_mul]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_succ_mul, ih]

theorem pam_left_distrib (a b c : PAM M) : a * (b + c) = a * b + a * c := by
  refine ind_pred (P := fun d : PAM M ↦ a * (b + d) = a * b + a * d)
    ⟨0, .eq (.mul (.var 1) (.add (.var 2) (.var 0)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_add_zero, pam_mul_zero, pam_add_zero]
  · rw [← succ_eq_add_one, pam_add_succ, pam_mul_succ, pam_mul_succ, ih, pam_add_assoc]

theorem pam_right_distrib (a b c : PAM M) : (a + b) * c = a * c + b * c := by
  rw [pam_mul_comm, pam_left_distrib, pam_mul_comm c a, pam_mul_comm c b]

theorem pam_mul_assoc (a b c : PAM M) : a * b * c = a * (b * c) := by
  refine ind_pred (P := fun d : PAM M ↦ a * b * d = a * (b * d))
    ⟨0, .eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))),
      fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩ ?_ (fun d ih ↦ ?_) c
  · simp [PAFormula.HoldsIn, PATerm.evalIn]; rfl
  · rw [pam_mul_zero, pam_mul_zero, pam_mul_zero]
  · rw [← succ_eq_add_one, pam_mul_succ, pam_mul_succ, pam_left_distrib, ih]

theorem pam_mul_one (a : PAM M) : a * 1 = a := by
  change a * succ 0 = a
  rw [pam_mul_succ, pam_mul_zero, pam_zero_add]

theorem pam_one_mul (a : PAM M) : 1 * a = a := by
  rw [pam_mul_comm, pam_mul_one]

/-- Standard natural cast into `PAM M`. -/
def ofNat (n : ℕ) : PAM M :=
  match n with
  | 0 => 0
  | n + 1 => ofNat n + 1

instance : CommSemiring (PAM M) where
  add := (· + ·)
  add_assoc := pam_add_assoc
  zero := 0
  zero_add := pam_zero_add
  add_zero := pam_add_zero
  nsmul := nsmulRec
  add_comm := pam_add_comm
  mul := (· * ·)
  left_distrib := pam_left_distrib
  right_distrib := pam_right_distrib
  zero_mul := pam_zero_mul
  mul_zero := pam_mul_zero
  mul_assoc := pam_mul_assoc
  one := 1
  one_mul := pam_one_mul
  mul_one := pam_mul_one
  natCast := ofNat
  natCast_zero := rfl
  natCast_succ _ := rfl
  npow := npowRec
  mul_comm := pam_mul_comm

@[simp]
theorem evalIn_ofNat (v : ℕ → PAM M) (n : ℕ) :
    PATerm.evalIn v (.ofNat n) = (n : PAM M) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PATerm.ofNat, ih]

/-- Every element of `PAM M` is either `0` or a successor `b + 1`. -/
theorem eq_zero_or_exists_succ (a : PAM M) : a = 0 ∨ ∃ b : PAM M, a = b + 1 := by
  refine ind_pred (P := fun c : PAM M ↦ c = 0 ∨ ∃ b : PAM M, c = b + 1)
    ⟨0, .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))),
      fun _ ↦ 0, fun c ↦ ?_⟩ (Or.inl rfl) (fun c _ ↦ Or.inr ⟨c, rfl⟩) a
  simp [PAFormula.HoldsIn]

theorem add_right_inj_pam {a b : PAM M} (c : PAM M) : a + c = b + c ↔ a = b := by
  refine ⟨?_, fun h ↦ h ▸ rfl⟩
  refine ind_pred (P := fun d ↦ a + d = b + d → a = b)
    ⟨0, .imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
      (.eq (.var 1) (.var 2)), fun | 1 => a | 2 => b | _ => 0, fun d ↦ ?_⟩
    (fun h ↦ by simpa using h) (fun d ih h ↦ ?_) c
  · simp [PAFormula.HoldsIn]
  · have h' : succ (a + d) = succ (b + d) := by
      rw [succ_eq_add_one, succ_eq_add_one, add_assoc, add_assoc]
      exact h
    exact ih ((inferInstance : ArithmeticLaws (PAM M)).succ_inj h')

theorem add_left_inj_pam {a b : PAM M} (c : PAM M) : c + a = c + b ↔ a = b := by
  rw [add_comm c a, add_comm c b]
  exact add_right_inj_pam c

theorem add_eq_zero_iff_pam {a b : PAM M} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩
  rcases eq_zero_or_exists_succ b with rfl | ⟨b', rfl⟩
  · rw [add_zero] at h
    exact ⟨h, rfl⟩
  · rw [← add_assoc] at h
    exact absurd h (add_one_ne_zero (a + b'))

/-! ## Section 2: Total Linear Order, Truncated Subtraction, and `ℕ` Embedding -/

theorem pam_le_trans {a b c : PAM M} : a ≤ b → b ≤ c → a ≤ c := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, (add_assoc a k₁ k₂).symm⟩

theorem pam_le_antisymm {a b : PAM M} : a ≤ b → b ≤ a → a = b := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, h⟩
  have hk : a + (k₁ + k₂) = a + 0 := by rw [← add_assoc, h, add_zero]
  have h0 : k₁ + k₂ = 0 := (add_left_inj_pam a).mp hk
  rw [(add_eq_zero_iff_pam.mp h0).1, add_zero]

theorem zero_le_pam (a : PAM M) : 0 ≤ a := ⟨a, zero_add a⟩

theorem pam_le_total (a b : PAM M) : a ≤ b ∨ b ≤ a := by
  refine ind_pred (P := fun c : PAM M ↦ a ≤ c ∨ c ≤ a)
    ⟨0, .or (paLe (.var 1) (.var 0)) (paLe (.var 0) (.var 1)),
      fun | 1 => a | _ => 0, fun c ↦ ?_⟩ (Or.inr (zero_le_pam a)) (fun c ih ↦ ?_) b
  · simp [PAFormula.HoldsIn, paLe_holdsIn_iff]
  · rcases ih with ⟨k, rfl⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k + 1, by ring⟩
    · rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
      · rw [add_zero] at hk
        subst hk
        exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨k', by rw [← hk]; ring⟩

theorem pam_lt_iff_le_not_ge (a b : PAM M) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨1 + k, by ring⟩, ?_⟩
    rintro ⟨m, hm⟩
    have h0 : a + ((k + m) + 1) = a + 0 := by
      calc a + ((k + m) + 1)
        _ = a + 1 + k + m := by ring
        _ = a := hm
        _ = a + 0 := (add_zero a).symm
    exact add_one_ne_zero (k + m) ((add_left_inj_pam a).mp h0)
  · rintro ⟨⟨k, rfl⟩, hnot⟩
    rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
    · rw [add_zero] at hnot
      exact absurd (pam_le_refl a) hnot
    · exact ⟨k', by ring⟩

noncomputable instance : LinearOrder (PAM M) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := pam_le_refl
  le_trans := @pam_le_trans M _ _
  lt_iff_le_not_ge := pam_lt_iff_le_not_ge
  le_antisymm := @pam_le_antisymm M _ _
  le_total := pam_le_total
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

@[simp]
theorem not_lt_zero_pam (a : PAM M) : ¬ a < 0 :=
  not_lt_of_ge (zero_le_pam a)

theorem le_zero_iff_pam {a : PAM M} : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le_pam a), fun h ↦ h ▸ le_rfl⟩

private theorem pos_iff_ne_zero_pam {a : PAM M} : 0 < a ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact lt_irrefl 0 h
  · intro h
    rcases eq_zero_or_exists_succ a with rfl | ⟨b, rfl⟩
    · exact absurd rfl h
    · exact ⟨b, by ring⟩

theorem lt_add_one_iff_le {a b : PAM M} : a < b + 1 ↔ a ≤ b := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (add_right_inj_pam 1).mp (by rw [← hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

private theorem le_add_one_iff {a b : PAM M} : a ≤ b + 1 ↔ a ≤ b ∨ a = b + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases eq_zero_or_exists_succ k with rfl | ⟨k', rfl⟩
    · rw [add_zero] at hk
      exact Or.inr hk
    · exact Or.inl ⟨k', (add_right_inj_pam 1).mp (by rw [← hk]; ring)⟩
  · rintro (⟨k, rfl⟩ | rfl)
    · exact ⟨k + 1, by ring⟩
    · exact le_rfl

theorem add_le_add_pam {a b c d : PAM M} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  rcases h₁ with ⟨i, rfl⟩
  rcases h₂ with ⟨j, rfl⟩
  exact ⟨i + j, by ring⟩

theorem add_lt_add_left_pam {a b : PAM M} (h : a < b) (c : PAM M) : c + a < c + b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k, by ring⟩

private theorem le_add_left_pam (a b : PAM M) : a ≤ b + a := ⟨b, add_comm a b⟩

private theorem mul_lt_mul_of_pos_left_pam {a b c : PAM M} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  rcases h with ⟨k, rfl⟩
  rcases eq_zero_or_exists_succ c with rfl | ⟨c', rfl⟩
  · exact absurd rfl (ne_of_gt hc)
  · exact ⟨c' + (c' + 1) * k, by ring⟩

theorem mul_left_cancel_pam {a b c : PAM M} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hc_pos : 0 < c := pos_iff_ne_zero_pam.mpr hc
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (mul_lt_mul_of_pos_left_pam hlt hc_pos))
  · rfl
  · exact absurd h (ne_of_gt (mul_lt_mul_of_pos_left_pam hgt hc_pos))

/-- Truncated subtraction on `PAM M`: returns the unique `k` with `b + k = a` when `b ≤ a`,
and `0` otherwise. -/
noncomputable instance : Sub (PAM M) :=
  ⟨fun a b ↦ if h : b ≤ a then Classical.choose h else 0⟩

theorem add_sub_of_le_pam {a b : PAM M} (h : b ≤ a) : b + (a - b) = a := by
  change b + (if h' : b ≤ a then Classical.choose h' else 0) = a
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

private theorem sub_add_cancel_pam {a b : PAM M} (h : b ≤ a) : a - b + b = a := by
  rw [add_comm]
  exact add_sub_of_le_pam h

theorem sub_eq_iff_eq_add_pam {a b c : PAM M} (h : b ≤ a) : a - b = c ↔ a = b + c := by
  constructor
  · rintro rfl
    exact (add_sub_of_le_pam h).symm
  · intro heq
    exact (add_left_inj_pam b).mp (by rw [add_sub_of_le_pam h, heq])

@[simp]
theorem add_sub_cancel_right_pam (a b : PAM M) : a + b - b = a := by
  rw [sub_eq_iff_eq_add_pam (le_add_left_pam b a), add_comm]

theorem sub_eq_zero_of_le_pam {a b : PAM M} (h : a ≤ b) : a - b = 0 := by
  by_cases hba : b ≤ a
  · have hab : a = b := le_antisymm h hba
    subst hab
    exact (sub_eq_iff_eq_add_pam le_rfl).mpr (add_zero a).symm
  · change (if h' : b ≤ a then Classical.choose h' else 0) = 0
    exact dite_eq_right_of_eq_false (eq_false hba)

/-- Initial-segment property: any element of `PAM M` strictly below a standard numeral `(n : PAM M)`
is itself a standard numeral `(k : PAM M)` with `k < n`. -/
theorem lt_natCast_iff {a : PAM M} {n : ℕ} :
    a < (n : PAM M) ↔ ∃ k : ℕ, k < n ∧ a = (k : PAM M) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, not_lt_zero_pam, Nat.not_lt_zero, false_and, exists_false]
  | succ n ih =>
    rw [Nat.cast_succ, lt_add_one_iff_le, le_iff_lt_or_eq, ih]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, rfl⟩
      · exact Or.inr rfl

@[simp]
theorem natCast_lt_iff {m n : ℕ} : (m : PAM M) < (n : PAM M) ↔ m < n := by
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := lt_natCast_iff.mp h
    by_contra hge
    have hle : (n : PAM M) ≤ (m : PAM M) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
      rw [Nat.cast_add]
      exact le_add_right_pam _ _
    exact not_lt_of_ge hle h
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact ⟨(d : PAM M), by ring⟩

@[simp]
theorem natCast_le_iff {m n : ℕ} : (m : PAM M) ≤ (n : PAM M) ↔ m ≤ n := by
  rw [← not_lt, ← Nat.not_lt, natCast_lt_iff]

@[simp]
theorem natCast_inj_pam {m n : ℕ} : (m : PAM M) = (n : PAM M) ↔ m = n := by
  constructor
  · intro h
    exact Nat.le_antisymm (natCast_le_iff.mp (le_of_eq h)) (natCast_le_iff.mp (le_of_eq h.symm))
  · rintro rfl; rfl

theorem zero_lt_one_pam : (0 : PAM M) < 1 := by
  simpa using (natCast_lt_iff (M := M) (m := 0) (n := 1)).mpr (by decide)

private theorem zero_lt_two_pam : (0 : PAM M) < 2 := by
  simpa using (natCast_lt_iff (M := M) (m := 0) (n := 2)).mpr (by decide)

theorem one_ne_zero_pam : (1 : PAM M) ≠ 0 :=
  ne_of_gt zero_lt_one_pam

theorem two_ne_zero_pam : (2 : PAM M) ≠ 0 :=
  ne_of_gt zero_lt_two_pam

omit [PAStructure M] [PAModel M] in
private theorem hasFree_false_of_maxVar_le_pam {φ : PAFormula} {w : ℕ} (h : φ.maxVar ≤ w) :
    φ.hasFree w = false := by
  induction φ with
  | bot => rfl
  | eq t₁ t₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, hasVar_false_of_freshVar_le h.1, hasVar_false_of_freshVar_le h.2]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, ih₁ h.1, ih₂ h.2]
  | all _ _ ih | ex _ _ ih =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.hasFree, ih h.2]

omit [PAStructure M] [PAModel M] in
private theorem freeFor_var_of_maxVar_le_pam {φ : PAFormula} {x w : ℕ} (h : φ.maxVar ≤ w) :
    φ.freeFor x (.var w) = true := by
  induction φ with
  | bot | eq _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    simp [PAFormula.freeFor, ih₁ h.1, ih₂ h.2]
  | all z _ ih | ex z _ ih =>
    simp only [PAFormula.maxVar, Nat.max_le] at h
    have hwz : w ≠ z := by omega
    simp [PAFormula.freeFor, PATerm.hasVar, hwz, ih h.2]

/-- Strong first-order induction on `PAM M` for any predicate equivalent to a `PAFormula`. -/
private theorem strong_ind_pred {P : PAM M → Prop}
    (hdef : ∃ (x : ℕ) (φ : PAFormula) (v : ℕ → PAM M),
      ∀ a : PAM M, PAFormula.HoldsIn (Function.update v x a) φ ↔ P a)
    (hstep : ∀ a : PAM M, (∀ b < a, P b) → P a) :
    ∀ a : PAM M, P a := by
  rcases hdef with ⟨x, φ, v, hiff⟩
  let y := max (x + 1) φ.maxVar
  have hyx : y ≠ x := by omega
  have hmax : φ.maxVar ≤ y := Nat.le_max_right _ _
  have hf_xy : φ.freeFor x (.var y) = true := freeFor_var_of_maxVar_le_pam hmax
  have hno_y : φ.hasFree y = false := hasFree_false_of_maxVar_le_pam hmax
  let ψ : PAFormula := .all y (.imp (paLe (.var y) (.var x)) (φ.subst x (.var y)))
  have hψ : ∀ n : PAM M,
      PAFormula.HoldsIn (Function.update v x n) ψ ↔ ∀ b ≤ n, P b := by
    intro n
    simp only [ψ, PAFormula.HoldsIn]
    refine forall_congr' fun b ↦ ?_
    set u := Function.update (Function.update v x n) y b
    have hu_y : u y = b := by simp [u]
    have hu_x : u x = n := by simp [u, hyx.symm]
    have hsub := holdsIn_subst u hf_xy
    have heq_u : Function.update u x (PATerm.evalIn u (.var y)) =
        Function.update (Function.update v y b) x b := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [u]
      · by_cases hzy : z = y
        · subst hzy; simp [u, hzx]
        · simp [u, hzx, hzy]
    have hy_drop : PAFormula.HoldsIn (Function.update (Function.update v y b) x b) φ ↔
        PAFormula.HoldsIn (Function.update v x b) φ := by
      rw [Function.update_comm hyx]
      exact holdsIn_update_of_hasFree_false _ b hno_y
    rw [paLe_holdsIn_iff, evalIn_var, evalIn_var, hu_y, hu_x, hsub, heq_u, hy_drop, hiff b]
  have hall : ∀ n : PAM M, ∀ b ≤ n, P b := by
    refine ind_pred (P := fun n ↦ ∀ b ≤ n, P b) ⟨x, ψ, v, hψ⟩ ?_ ?_
    · intro b hb
      rw [le_zero_iff_pam.mp hb]
      exact hstep 0 fun c hc ↦ absurd hc (not_lt_zero_pam c)
    · intro n ih b hb
      rcases le_iff_lt_or_eq.mp hb with hlt | rfl
      · exact ih b (lt_add_one_iff_le.mp hlt)
      · exact hstep (n + 1) fun c hc ↦ ih c (lt_add_one_iff_le.mp hc)
  exact fun a ↦ hall a a le_rfl

end Model
end PAM

namespace Internal
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model PAM Translation
variable {M : Type*} [PAStructure M] [PAModel M]

/-- Full PA is the specialization admitting every translated induction formula. -/
theorem pam_models_PA : PAM M ⊨ OpenTuring.Arithmetic.Model.PA :=
  models_withInduction_pam (admitted := fun _ => True) (fun _ _ => True) (fun _ _ _ => trivial)

/-! The model and order dictionary is independent of the nominal code operations. -/

omit [PAModel M] in
theorem leA_pam_iff (x y : PAM M) : leA (PAM M) x y ↔ x ≤ y := Iff.rfl

theorem ltA_pam_iff (x y : PAM M) : ltA (PAM M) x y ↔ x < y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam] at hz
    rw [← hz]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [addA_pam, succA_pam]
    rw [← hz]
    ring

@[simp] theorem ofNatA_pam (n : ℕ) : ofNatA (PAM M) n = (n : PAM M) := by
  induction n with
  | zero => simp [ofNatA]
  | succ k ih =>
    simp only [ofNatA, succA_pam, ih, Nat.cast_succ]

end Internal

namespace PAM
open Internal Translation OpenTuring.Arithmetic.Model
section Model
variable {M : Type*} [PAStructure M] [PAModel M]

/-! ## Section 3: Euclidean Division and Code Operations -/

theorem div_mod_exists {b : PAM M} (hb : 0 < b) (a : PAM M) :
    ∃ q r : PAM M, a = b * q + r ∧ r < b := by
  obtain ⟨q, r, spec⟩ := pa_divMod_exists (pam_models_PA (M := M)) a b
  rcases spec with ⟨zero, _, _⟩ | ⟨_, eq, residual⟩
  · exact ((ne_of_gt hb) zero).elim
  · exact ⟨q, r, eq, (ltA_pam_iff _ _).mp residual⟩

private theorem div_mod_unique {b q₁ r₁ q₂ r₂ : PAM M} (hr₁ : r₁ < b) (hr₂ : r₂ < b)
    (h : b * q₁ + r₁ = b * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have nz : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le_pam r₁) hr₁)
  exact pa_divMod_uniq (pam_models_PA (M := M))
    (.inr ⟨nz, rfl, (ltA_pam_iff _ _).mpr hr₁⟩)
    (.inr ⟨nz, h, (ltA_pam_iff _ _).mpr hr₂⟩)

noncomputable instance : Div (PAM M) :=
  ⟨fun a b ↦ if hb : 0 < b then Classical.choose (div_mod_exists hb a) else 0⟩

noncomputable instance : Mod (PAM M) :=
  ⟨fun a b ↦ if hb : 0 < b then
    Classical.choose (Classical.choose_spec (div_mod_exists hb a)) else a⟩

theorem div_add_mod_pam (a b : PAM M) : b * (a / b) + a % b = a := by
  by_cases hb : 0 < b
  · have hq : a / b = Classical.choose (div_mod_exists hb a) :=
      dite_eq_left_of_eq_true (eq_true hb)
    have hr : a % b = Classical.choose (Classical.choose_spec (div_mod_exists hb a)) :=
      dite_eq_left_of_eq_true (eq_true hb)
    rw [hq, hr]
    exact (Classical.choose_spec (Classical.choose_spec (div_mod_exists hb a))).1.symm
  · have h0 : b = 0 := le_zero_iff_pam.mp (le_of_not_gt hb)
    subst h0
    have hr : a % (0 : PAM M) = a := dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))
    rw [hr, zero_mul, zero_add]

theorem mod_lt_pam (a : PAM M) {b : PAM M} (hb : 0 < b) : a % b < b := by
  have hr : a % b = Classical.choose (Classical.choose_spec (div_mod_exists hb a)) :=
    dite_eq_left_of_eq_true (eq_true hb)
  rw [hr]
  exact (Classical.choose_spec (Classical.choose_spec (div_mod_exists hb a))).2

theorem div_mod_eq_iff {a b q r : PAM M} (hr : r < b) :
    a / b = q ∧ a % b = r ↔ a = b * q + r := by
  have hb : 0 < b := lt_of_le_of_lt (zero_le_pam r) hr
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (div_add_mod_pam a b).symm
  · intro ha
    exact div_mod_unique (mod_lt_pam a hb) hr (by rw [div_add_mod_pam, ha])

/-- Low bit (`Fin 2`) of an element of `PAM M`. -/
noncomputable def mBit (a : PAM M) : Fin 2 :=
  if a % 2 = 0 then 0 else 1

/-- Cantor pairing $x + \frac{(x + y)(x + y + 1)}{2}$ on `PAM M`. -/
noncomputable def mPair (x y : PAM M) : PAM M :=
  x + ((x + y) * (x + y + 1)) / 2

/-- Gödel's $\beta$-function $c \bmod (1 + (i + 1) d)$ on `PAM M`. -/
noncomputable def mBeta (c d i : PAM M) : PAM M :=
  c % (1 + (i + 1) * d)

end Model
end PAM

namespace Internal
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model PAM Translation
variable {M : Type*} [PAStructure M] [PAModel M]

private theorem div_zero_pam' (a : PAM M) : a / 0 = 0 := dite_eq_right (lt_irrefl _)

private theorem mod_zero_pam' (a : PAM M) : a % 0 = a := dite_eq_right (lt_irrefl _)

private theorem divModA_pam (a b : PAM M) :
    divA (PAM M) a b = a / b ∧ modA (PAM M) a b = a % b := by
  have hPA := pam_models_PA (M := M)
  by_cases hb : b = 0
  · subst hb
    exact ⟨(pa_div_zero hPA a).trans (div_zero_pam' a).symm,
      (pa_mod_zero hPA a).trans (mod_zero_pam' a).symm⟩
  · have hpos : 0 < b := lt_of_le_of_ne (zero_le_pam b) (Ne.symm hb)
    exact pa_div_eq_of_eq_mul_add hPA hb (div_add_mod_pam a b).symm
      ((ltA_pam_iff _ _).mpr (mod_lt_pam a hpos))

theorem divA_pam_eq (a b : PAM M) : divA (PAM M) a b = a / b := (divModA_pam a b).1

theorem modA_pam_eq (a b : PAM M) : modA (PAM M) a b = a % b := (divModA_pam a b).2

/-- Both pairings add the first coordinate to the triangular number. -/
theorem cPairA_pam_eq (x y : PAM M) : cPairA (PAM M) x y = mPair x y := by
  unfold cPairA triA mPair
  rw [divA_pam_eq]
  simp only [addA_pam, mulA_pam, succA_pam, ofNatA_pam, Nat.cast_ofNat]
  exact add_comm _ _

theorem betaA_pam_eq (c d i : PAM M) : betaA (PAM M) c d i = mBeta c d i := by
  unfold betaA mBeta
  rw [modA_pam_eq]
  simp only [succA_pam, mulA_pam]
  congr 1
  ring

end Internal

namespace PAM
open Internal Translation OpenTuring.Arithmetic.Model
section Model
variable {M : Type*} [PAStructure M] [PAModel M]

/-! ## Section 4: Cantor pairing laws -/

theorem two_mul_mPair (x y : PAM M) :
    2 * mPair x y = 2 * x + (x + y) * (x + y + 1) := by
  have hPA := pam_models_PA (M := M)
  have triangle := pa_mul_two_tri hPA (x + y)
  rw [← cPairA_pam_eq]
  unfold cPairA
  simp only [ofNatA_pam, addA_pam, mulA_pam, succA_pam, Nat.cast_ofNat] at triangle ⊢
  rw [mul_add, triangle]
  ac_rfl

@[simp]
theorem mPair_zero_zero : mPair (0 : PAM M) 0 = 0 := by
  apply mul_left_cancel_pam two_ne_zero_pam
  rw [two_mul_mPair]
  ring

theorem paCantorPairEq_holdsIn_iff (v : ℕ → PAM M) (x y z : PATerm) :
    PAFormula.HoldsIn v (paCantorPairEq x y z) ↔
      PATerm.evalIn v z = mPair (PATerm.evalIn v x) (PATerm.evalIn v y) := by
  unfold paCantorPairEq
  simp only [PAFormula.HoldsIn, evalIn_mul, evalIn_add, evalIn_succ, evalIn_ofNat, Nat.cast_ofNat]
  rw [← two_mul_mPair]
  exact ⟨mul_left_cancel_pam two_ne_zero_pam, fun h ↦ h ▸ rfl⟩

theorem mPair_injective {x₁ y₁ x₂ y₂ : PAM M} (h : mPair x₁ y₁ = mPair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  apply pa_cPair_inj (pam_models_PA (M := M))
  simpa only [cPairA_pam_eq] using h

theorem mPair_surjective (z : PAM M) : ∃ x y : PAM M, mPair x y = z := by
  exact ⟨cFstA (PAM M) z, cSndA (PAM M) z, by
    rw [← cPairA_pam_eq, pa_cPair_cUnpair (pam_models_PA (M := M))]⟩

/-- Inverse Cantor unpairing on `PAM M`. -/
noncomputable def mUnpair (z : PAM M) : PAM M × PAM M :=
  (Classical.choose (mPair_surjective z),
   Classical.choose (Classical.choose_spec (mPair_surjective z)))

@[simp]
theorem mPair_mUnpair (z : PAM M) : mPair (mUnpair z).1 (mUnpair z).2 = z :=
  Classical.choose_spec (Classical.choose_spec (mPair_surjective z))

@[simp]
theorem mUnpair_mPair (x y : PAM M) : mUnpair (mPair x y) = (x, y) := by
  obtain ⟨hx, hy⟩ := mPair_injective (mPair_mUnpair (mPair x y))
  exact Prod.ext hx hy

end Model
end PAM

namespace Internal
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model PAM Translation
variable {M : Type*} [PAStructure M] [PAModel M]

/-- The two inverse Cantor operations recover the same ordered pair. -/
theorem cUnpairA_pam_eq (z : PAM M) : cUnpairA (PAM M) z = mUnpair z := by
  have eq : cPairA (PAM M) (cFstA (PAM M) z) (cSndA (PAM M) z) =
      cPairA (PAM M) (mUnpair z).1 (mUnpair z).2 := by
    rw [pa_cPair_cUnpair pam_models_PA, cPairA_pam_eq, mPair_mUnpair]
  obtain ⟨left, right⟩ := pa_cPair_inj pam_models_PA eq
  exact Prod.ext left right

end Internal

namespace PAM
open Internal Translation OpenTuring.Arithmetic.Model
section Model
variable {M : Type*} [PAStructure M] [PAModel M]

theorem le_mPair_left (x y : PAM M) : x ≤ mPair x y :=
  ⟨((x + y) * (x + y + 1)) / 2, rfl⟩

theorem le_mPair_right (x y : PAM M) : y ≤ mPair x y := by
  rw [← cPairA_pam_eq]
  exact (leA_pam_iff _ _).mp (pa_right_le_cPair (pam_models_PA (M := M)) x y)

theorem ind1 {P : PAM M → Prop} (hP : PADef1 P) (h0 : P 0) (hs : ∀ a : PAM M, P a → P (a + 1)) :
    ∀ a : PAM M, P a := by
  rcases hP with ⟨φ, v, hφ⟩
  refine ind_pred (P := P) ⟨0, φ, v, fun a ↦ ?_⟩ h0 hs
  have heq : Function.update v 0 a = paEnv v (fun _ : Fin 1 ↦ a) := by
    funext x
    rcases x with _ | x
    · rw [Function.update_self, paEnv_lt _ _ (Nat.zero_lt_one)]
    · rw [Function.update_of_ne (Nat.succ_ne_zero x), paEnv_ge _ _ (by omega)]
  rw [heq]
  exact hφ _

theorem strong_ind1 {P : PAM M → Prop} (hP : PADef1 P)
    (hstep : ∀ a : PAM M, (∀ b < a, P b) → P a) : ∀ a : PAM M, P a := by
  rcases hP with ⟨φ, v, hφ⟩
  refine strong_ind_pred (P := P) ⟨0, φ, v, fun a ↦ ?_⟩ hstep
  have heq : Function.update v 0 a = paEnv v (fun _ : Fin 1 ↦ a) := by
    funext x
    rcases x with _ | x
    · rw [Function.update_self, paEnv_lt _ _ (Nat.zero_lt_one)]
    · rw [Function.update_of_ne (Nat.succ_ne_zero x), paEnv_ge _ _ (by omega)]
  rw [heq]
  exact hφ _


theorem paDef_lt {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PADefN k (fun args ↦ f args < g args) :=
  paDefN_congr (fun _ ↦ lt_iff_le_and_ne.symm)
    (paDef_and (paDef_le hf hg) (paDef_not (paDef_eq hf hg)))


theorem paFun_sub {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args - g args) := by
  let z : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ a (Fin.last k)
  let f' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ f (Fin.init a)
  let g' : (Fin (k + 1) → PAM M) → PAM M := fun a ↦ g (Fin.init a)
  have hz : PAFunN (k + 1) z := paFun_proj (Fin.last k)
  have hf' : PAFunN (k + 1) f' := paFun_weaken hf
  have hg' : PAFunN (k + 1) g' := paFun_weaken hg
  refine paDefN_congr (fun a ↦ ?_)
    (paDef_or
      (paDef_and (paDef_le hg' hf') (paDef_eq (paFun_add hg' hz) hf'))
      (paDef_and (paDef_lt hf' hg') (paDef_eq hz (paFun_const 0))))
  dsimp only [z, f', g']
  by_cases hle : g (Fin.init a) ≤ f (Fin.init a)
  · have hnotlt : ¬ f (Fin.init a) < g (Fin.init a) := not_lt_of_ge hle
    simp only [hle, true_and, hnotlt, false_and, or_false]
    rw [eq_comm (a := a (Fin.last k)), sub_eq_iff_eq_add_pam hle, eq_comm]
  · have hlt : f (Fin.init a) < g (Fin.init a) := lt_of_not_ge hle
    have hsub0 : f (Fin.init a) - g (Fin.init a) = 0 := sub_eq_zero_of_le_pam (le_of_lt hlt)
    simp [hle, hlt, hsub0]

theorem paFun_div {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args / g args) := by
  apply PAFunN.ofFinite
  simpa only [divA_pam_eq] using
    (pa_definableFun2_div (pam_models_PA (M := M))).app₂ hf.toFinite hg.toFinite

theorem paFun_mod {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ f args % g args) := by
  apply PAFunN.ofFinite
  simpa only [modA_pam_eq] using
    (pa_definableFun2_mod (pam_models_PA (M := M))).app₂ hf.toFinite hg.toFinite

theorem paFun_mPair {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (hf : PAFunN k f) (hg : PAFunN k g) : PAFunN k (fun args ↦ mPair (f args) (g args)) := by
  apply PAFunN.ofFinite
  simpa only [cPairA_pam_eq] using
    (pa_definableFun2_cPair (pam_models_PA (M := M))).app₂ hf.toFinite hg.toFinite

theorem paFun_mUnpair_fst {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun args ↦ (mUnpair (f args)).1) := by
  apply PAFunN.ofFinite
  simpa only [cFstA, cUnpairA_pam_eq] using
    (pa_definableFun1_cFst (pam_models_PA (M := M))).comp hf.toFinite

theorem paFun_mUnpair_snd {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun args ↦ (mUnpair (f args)).2) := by
  apply PAFunN.ofFinite
  simpa only [cSndA, cUnpairA_pam_eq] using
    (pa_definableFun1_cSnd (pam_models_PA (M := M))).comp hf.toFinite

/-! ## Section 5: Gödel's $\beta$-Function, `mBeta_snoc`, and `mBeta_concat` -/

theorem paFun_mBeta {k : ℕ} {fc fd fi : (Fin k → PAM M) → PAM M}
    (hc : PAFunN k fc) (hd : PAFunN k fd) (hi : PAFunN k fi) :
    PAFunN k (fun args ↦ mBeta (fc args) (fd args) (fi args)) :=
  paFun_mod hc (paFun_add (paFun_const 1) (paFun_mul (paFun_add hi (paFun_const 1)) hd))

/-- Extend a β-code by one entry using the PA model extension theorem. -/
theorem mBeta_snoc (n c d val : PAM M) :
    ∃ c' d' : PAM M, (∀ i < n, mBeta c' d' i = mBeta c d i) ∧ mBeta c' d' n = val := by
  simpa only [ltA_pam_iff, betaA_pam_eq] using
    pa_beta_extend (pam_models_PA (M := M)) c d n val

/-- Concatenate half-open segments. For a nonempty prefix the inclusive splice
ends its first segment at the predecessor of the offset. -/
theorem mBeta_concat (n₁ c₁ d₁ n₂ c₂ d₂ : PAM M) :
    ∃ c' d' : PAM M,
      (∀ i < n₁, mBeta c' d' i = mBeta c₁ d₁ i) ∧
      (∀ j < n₂, mBeta c' d' (n₁ + j) = mBeta c₂ d₂ j) := by
  have h := pam_models_PA (M := M)
  rcases pa_cases h n₁ with rfl | ⟨k, rfl⟩
  · exact ⟨c₂, d₂, fun i hi => False.elim (not_lt_zero_pam _ hi), fun j _ => by rw [zeroA_pam, zero_add]⟩
  · have lt := (pa_lt_succ_iff_le h).mpr (pa_le_refl h k)
    obtain ⟨c, d, first, second⟩ := pa_beta_splice h k c₁ d₁ n₂ c₂ d₂ (succA _ k)
      ((pa_lt_iff_le_and_ne h).mp lt).1 (fun e => (((pa_lt_iff_le_and_ne h).mp lt).2 e).elim)
    refine ⟨c, d, fun i hi => ?_, fun j hj => ?_⟩
    · simpa only [betaA_pam_eq] using first i ((pa_lt_succ_iff_le h).mp ((ltA_pam_iff _ _).mpr hi))
    · simpa only [betaA_pam_eq, addA_pam] using
        second j ((pa_lt_iff_le_and_ne h).mp ((ltA_pam_iff _ _).mpr hj)).1

end Model
end PAM
end OpenTuring.ClassicalProof.Arithmetic
