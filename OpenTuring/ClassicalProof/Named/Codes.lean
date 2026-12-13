/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.Formula
public import OpenTuring.Encoding.Pairing.Cantor

/-! Cantor-coded named formulas, variable occurrence and structural recursion. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

open OpenTuring.Encoding.Pairing

theorem cUnpair_dec_fst_lt {c : Nat} (hc : ¬ c < 4) : (Cantor.unpair ((c - 4) / 4)).1 < c := by
  have := Cantor.unpair_left_le ((c - 4) / 4); omega

theorem cUnpair_dec_snd_lt {c : Nat} (hc : ¬ c < 4) : (Cantor.unpair ((c - 4) / 4)).2 < c := by
  have := Cantor.unpair_right_le ((c - 4) / 4); omega

def cI (a b : Nat) : Nat := 4 * Cantor.pair a b + 4
def cQ (x a : Nat) : Nat := 4 * Cantor.pair a x + 5
def cM (a b : Nat) : Nat := 4 * Cantor.pair a b + 6
def cE (a b : Nat) : Nat := 4 * Cantor.pair a b + 7
abbrev cF : Nat := 2

theorem left_le_cI (a b : Nat) : a ≤ cI a b := by
  unfold cI; have := Cantor.left_le a b; omega

theorem right_le_cI (a b : Nat) : b ≤ cI a b := by
  unfold cI; have := Cantor.right_le a b; omega

theorem left_lt_cI (a b : Nat) : a < cI a b := by
  unfold cI; have := Cantor.left_le a b; omega

theorem right_lt_cI (a b : Nat) : b < cI a b := by
  unfold cI; have := Cantor.right_le a b; omega

theorem left_lt_cM (a b : Nat) : a < cM a b := by
  unfold cM; have := Cantor.left_le a b; omega

theorem right_lt_cM (a b : Nat) : b < cM a b := by
  unfold cM; have := Cantor.right_le a b; omega

theorem left_lt_cE (a b : Nat) : a < cE a b := by
  unfold cE; have := Cantor.left_le a b; omega

theorem right_lt_cE (a b : Nat) : b < cE a b := by
  unfold cE; have := Cantor.right_le a b; omega

theorem right_lt_cQ (x a : Nat) : x < cQ x a := by
  unfold cQ; have := Cantor.right_le a x; omega

theorem body_lt_cQ (x a : Nat) : a < cQ x a := by
  unfold cQ; have := Cantor.left_le a x; omega

/-- Every code `≥ 4` is exactly one of `cI`, `cQ`, `cM`, `cE` applied to its unpaired components. -/
theorem code_cases {c : Nat} (hc : ¬ c < 4) :
    ((c - 4) % 4 = 0 ∧ c = cI (Cantor.unpair ((c - 4) / 4)).1 (Cantor.unpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 1 ∧ c = cQ (Cantor.unpair ((c - 4) / 4)).2 (Cantor.unpair ((c - 4) / 4)).1) ∨
    ((c - 4) % 4 = 2 ∧ c = cM (Cantor.unpair ((c - 4) / 4)).1 (Cantor.unpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 3 ∧ c = cE (Cantor.unpair ((c - 4) / 4)).1 (Cantor.unpair ((c - 4) / 4)).2) := by
  have hre := Cantor.pair_unpair ((c - 4) / 4)
  have hdm := Nat.div_add_mod (c - 4) 4
  have hlt : (c - 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold cI cQ cM cE
  match h : (c - 4) % 4, hlt with
  | 0, _ => exact Or.inl ⟨rfl, by omega⟩
  | 1, _ => exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  | 3, _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  | n + 4, hn => exact absurd hn (by omega)

/-- Structural induction principle over codes (atoms `< 4` and the four tags). -/
theorem code_rec {P : Nat → Prop} (hatom : ∀ c, c < 4 → P c)
    (hI : ∀ a b, P a → P b → P (cI a b)) (hQ : ∀ x a, P a → P (cQ x a))
    (hM : ∀ a b, P (cM a b)) (hE : ∀ a b, P (cE a b)) : ∀ c, P c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    if hc : c < 4 then exact hatom c hc
    else
      have h1 := cUnpair_dec_fst_lt hc
      have h2 := cUnpair_dec_snd_lt hc
      rcases code_cases hc with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
      · rw [he]; exact hI _ _ (ih _ h1) (ih _ h2)
      · rw [he]; exact hQ _ _ (ih _ h1)
      · rw [he]; exact hM _ _
      · rw [he]; exact hE _ _

theorem dec_cI (a b : Nat) : (cI a b - 4) / 4 = Cantor.pair a b ∧ (cI a b - 4) % 4 = 0 := by
  unfold cI; constructor <;> omega
theorem dec_cQ (x a : Nat) : (cQ x a - 4) / 4 = Cantor.pair a x ∧ (cQ x a - 4) % 4 = 1 := by
  unfold cQ; constructor <;> omega
theorem dec_cM (a b : Nat) : (cM a b - 4) / 4 = Cantor.pair a b ∧ (cM a b - 4) % 4 = 2 := by
  unfold cM; constructor <;> omega
theorem dec_cE (a b : Nat) : (cE a b - 4) / 4 = Cantor.pair a b ∧ (cE a b - 4) % 4 = 3 := by
  unfold cE; constructor <;> omega

theorem not_lt4_cI (a b : Nat) : ¬ cI a b < 4 := by unfold cI; omega
theorem not_lt4_cQ (x a : Nat) : ¬ cQ x a < 4 := by unfold cQ; omega
theorem not_lt4_cM (a b : Nat) : ¬ cM a b < 4 := by unfold cM; omega
theorem not_lt4_cE (a b : Nat) : ¬ cE a b < 4 := by unfold cE; omega

def cImpList : List Nat → Nat → Nat
  | [], φ => φ
  | a :: L, φ => cI a (cImpList L φ)

/-- Pure `natEq`-based variable occurrence predicate on raw codes (zero `Classical.choice`). -/
def cUsesVar (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cUsesVar v (Cantor.unpair ((c - 4) / 4)).1 || cUsesVar v (Cantor.unpair ((c - 4) / 4)).2
    | 1 => natEq v (Cantor.unpair ((c - 4) / 4)).2 || cUsesVar v (Cantor.unpair ((c - 4) / 4)).1
    | _ => natEq v (Cantor.unpair ((c - 4) / 4)).1 || natEq v (Cantor.unpair ((c - 4) / 4)).2
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

/-- Pure-`{M'}` codes: no `E` tag, and atoms restricted to `0` (trivial theorem) and `cF = 2`. -/
def cPureMem (c : Nat) : Bool :=
  if _hc : c < 4 then natEq c 0 || natEq c 2
  else
    match (c - 4) % 4 with
    | 0 => cPureMem (Cantor.unpair ((c - 4) / 4)).1 && cPureMem (Cantor.unpair ((c - 4) / 4)).2
    | 1 => cPureMem (Cantor.unpair ((c - 4) / 4)).1
    | 2 => true
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

/-! ### Simp Lemmas for `cUsesVar`, `cBoundIn`, `cPureMem`, `cSubst` -/

theorem cUsesVar_lt4 (v : Nat) {c : Nat} (hc : c < 4) : cUsesVar v c = false := by
  rw [cUsesVar, dite_eq_left hc]

theorem cUsesVar_cI (v a b : Nat) : cUsesVar v (cI a b) = (cUsesVar v a || cUsesVar v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cUsesVar_cQ (v x a : Nat) : cUsesVar v (cQ x a) = (natEq v x || cUsesVar v a) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cUsesVar_cM (v a b : Nat) : cUsesVar v (cM a b) = (natEq v a || natEq v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).1, (dec_cM a b).2]

theorem cUsesVar_cE (v a b : Nat) : cUsesVar v (cE a b) = (natEq v a || natEq v b) := by
  rw [cUsesVar, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).1, (dec_cE a b).2]

theorem cUsesVar_cF (v : Nat) : cUsesVar v cF = false := cUsesVar_lt4 v (by decide)

theorem cPureMem_cI (a b : Nat) : cPureMem (cI a b) = (cPureMem a && cPureMem b) := by
  rw [cPureMem, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cPureMem_cQ (x a : Nat) : cPureMem (cQ x a) = cPureMem a := by
  rw [cPureMem, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cPureMem_cM (a b : Nat) : cPureMem (cM a b) = true := by
  rw [cPureMem, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).2]

theorem cPureMem_cE (a b : Nat) : cPureMem (cE a b) = false := by
  rw [cPureMem, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).2]

theorem cPureMem_cF : cPureMem cF = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_zero : cPureMem 0 = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_lt4 {c : Nat} (hc : c < 4) (hp : cPureMem c = true) : c = 0 ∨ c = 2 := by
  rw [cPureMem, dite_eq_left hc] at hp
  simp only [Bool.or_eq_true, natEq_eq_true] at hp
  exact hp

theorem cUsesVar_of_le {v c : Nat} (h : c ≤ v) : cUsesVar v c = false := by
  revert h
  refine code_rec (P := fun c => c ≤ v → cUsesVar v c = false) ?_ ?_ ?_ ?_ ?_ c
  · intro c hc _; exact cUsesVar_lt4 v hc
  · intro a b iha ihb h
    have ha := left_lt_cI a b; have hb := right_lt_cI a b
    rw [cUsesVar_cI, iha (by omega), ihb (by omega)]; rfl
  · intro x a iha h
    have hx := right_lt_cQ x a; have ha := body_lt_cQ x a
    rw [cUsesVar_cQ, iha (by omega), natEq_false_of_ne (by omega)]; rfl
  · intro a b h
    have ha := left_lt_cM a b; have hb := right_lt_cM a b
    rw [cUsesVar_cM, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl
  · intro a b h
    have ha := left_lt_cE a b; have hb := right_lt_cE a b
    rw [cUsesVar_cE, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl

end OpenTuring.ClassicalProof.Named
