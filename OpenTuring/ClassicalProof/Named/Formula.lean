/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

/-! Named membership formulas, substitution and fresh binders. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

/-- Axiom-free boolean equality on `Nat` (avoids `Std.LawfulBEqOrd` pulling `Classical.choice`). -/
def natEq (a b : Nat) : Bool := if a = b then true else false

@[simp] theorem natEq_self (a : Nat) : natEq a a = true := by
  unfold natEq; exact ite_eq_left rfl

theorem natEq_eq_true {a b : Nat} : natEq a b = true ↔ a = b := by
  unfold natEq
  if h : a = b then
    rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  else
    rw [ite_eq_right h]; exact ⟨fun hc => Bool.noConfusion hc, fun he => absurd he h⟩

theorem natEq_eq_false {a b : Nat} : natEq a b = false ↔ a ≠ b := by
  unfold natEq
  if h : a = b then
    rw [ite_eq_left h]; exact ⟨fun hc => Bool.noConfusion hc, fun hne => absurd h hne⟩
  else
    rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem natEq_false_of_ne {a b : Nat} (h : a ≠ b) : natEq a b = false :=
  natEq_eq_false.mpr h


inductive FOFormula : Type where
  | bot : FOFormula
  | eq (x y : Nat) : FOFormula
  | mem (x y : Nat) : FOFormula
  | imp (φ ψ : FOFormula) : FOFormula
  | all (x : Nat) (φ : FOFormula) : FOFormula
  deriving DecidableEq, Repr

namespace FOFormula

abbrev not (φ : FOFormula) : FOFormula := .imp φ .bot
abbrev and (φ ψ : FOFormula) : FOFormula := .not (.imp φ (.not ψ))
abbrev or (φ ψ : FOFormula) : FOFormula := .imp (.not φ) ψ
abbrev iff (φ ψ : FOFormula) : FOFormula := .and (.imp φ ψ) (.imp ψ φ)
abbrev ex (x : Nat) (φ : FOFormula) : FOFormula := .not (.all x (.not φ))

/-- Whether variable `v` occurs anywhere (free or bound) in `φ`. -/
def usesVar (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .imp φ ψ => φ.usesVar v || ψ.usesVar v
  | .all x φ => natEq v x || φ.usesVar v

/-- Whether variable `v` occurs free in `φ`. -/
def hasFree (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .imp φ ψ => φ.hasFree v || ψ.hasFree v
  | .all x φ => !natEq v x && φ.hasFree v

/-- Whether variable `v` occurs as a quantifier binder in `φ`. -/
def hasBound (v : Nat) : FOFormula → Bool
  | .bot => false
  | .eq _ _ => false
  | .mem _ _ => false
  | .imp φ ψ => φ.hasBound v || ψ.hasBound v
  | .all x φ => natEq v x || φ.hasBound v

/-- Strict upper bound on all variable indices occurring (free or bound) in `φ`. -/
def freshVar : FOFormula → Nat
  | .bot => 0
  | .eq x y => max (x + 1) (y + 1)
  | .mem x y => max (x + 1) (y + 1)
  | .imp φ ψ => max φ.freshVar ψ.freshVar
  | .all x φ => max (x + 1) φ.freshVar

/-- Strict upper bound on all variable indices in a list of formulas. -/
def freshVarList : List FOFormula → Nat
  | [] => 0
  | φ :: Γ => max φ.freshVar (freshVarList Γ)

/-- Capture-avoiding single-variable substitution `φ[x := y]` (when `y` is not bound in `φ`). -/
def subst (x y : Nat) : FOFormula → FOFormula
  | .bot => .bot
  | .eq a b => .eq (if a = x then y else a) (if b = x then y else b)
  | .mem a b => .mem (if a = x then y else a) (if b = x then y else b)
  | .imp φ ψ => .imp (φ.subst x y) (ψ.subst x y)
  | .all z φ => if z = x then .all z φ else .all z (φ.subst x y)

/-- Rename all bound variables in `φ` so that every binder is strictly `≥ B`. -/
def renameBinders : FOFormula → Nat → FOFormula × Nat
  | .bot, B => (.bot, B)
  | .eq x y, B => (.eq x y, B)
  | .mem x y, B => (.mem x y, B)
  | .imp φ ψ, B =>
    let r1 := renameBinders φ B
    let r2 := renameBinders ψ r1.2
    (.imp r1.1 r2.1, r2.2)
  | .all x φ, B =>
    let r := renameBinders φ (max B (max (x + 1) φ.freshVar))
    let y := max r.2 (max (x + 1) r.1.freshVar)
    (.all y (r.1.subst x y), y + 1)

/-- Convenience wrapper returning the binder-renamed formula whose binders are all `≥ B`. -/
def freshAlpha (B : Nat) (φ : FOFormula) : FOFormula := (renameBinders φ B).1

/-! ### Pure Constructive Variable-Hygiene Lemmas -/

theorem usesVar_eq_hasFree_or_hasBound (v : Nat) :
    ∀ (φ : FOFormula), φ.usesVar v = (φ.hasFree v || φ.hasBound v)
  | .bot => rfl
  | .eq _ _ => by simp [usesVar, hasFree, hasBound]
  | .mem _ _ => by simp [usesVar, hasFree, hasBound]
  | .imp φ ψ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ,
      usesVar_eq_hasFree_or_hasBound v ψ]
    cases φ.hasFree v <;> cases φ.hasBound v <;> cases ψ.hasFree v <;> cases ψ.hasBound v <;> rfl
  | .all x φ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ]
    cases natEq v x <;> cases φ.hasFree v <;> cases φ.hasBound v <;> rfl

theorem usesVar_of_ge_freshVar : ∀ (φ : FOFormula) {v : Nat}, φ.freshVar ≤ v → φ.usesVar v = false
  | .bot, _, _ => rfl
  | .eq x y, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have hy : v ≠ y := by omega
    simp [usesVar, natEq_false_of_ne hx, natEq_false_of_ne hy]
  | .mem x y, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have hy : v ≠ y := by omega
    simp [usesVar, natEq_false_of_ne hx, natEq_false_of_ne hy]
  | .imp φ ψ, v, h => by
    simp only [freshVar] at h
    have h1 : φ.freshVar ≤ v := Nat.le_trans (Nat.le_max_left _ _) h
    have h2 : ψ.freshVar ≤ v := Nat.le_trans (Nat.le_max_right _ _) h
    simp [usesVar, usesVar_of_ge_freshVar φ h1, usesVar_of_ge_freshVar ψ h2]
  | .all x φ, v, h => by
    simp only [freshVar] at h
    have hx : v ≠ x := by omega
    have h1 : φ.freshVar ≤ v := Nat.le_trans (Nat.le_max_right _ _) h
    simp [usesVar, natEq_false_of_ne hx, usesVar_of_ge_freshVar φ h1]

theorem freshVar_le_freshVarList {φ : FOFormula} {Γ : List FOFormula} (h : φ ∈ Γ) :
    φ.freshVar ≤ freshVarList Γ := by
  induction Γ with
  | nil => cases h
  | cons ψ Δ ih =>
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hm => exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem usesVar_mem_of_ge_freshVarList {Γ : List FOFormula} {v : Nat} (hv : freshVarList Γ ≤ v) :
    ∀ ψ ∈ Γ, ψ.usesVar v = false := fun ψ hψ =>
  usesVar_of_ge_freshVar ψ (Nat.le_trans (freshVar_le_freshVarList hψ) hv)

theorem hasBound_eq_false_of_usesVar : ∀ {v : Nat} {φ : FOFormula},
    φ.usesVar v = false → φ.hasBound v = false
  | _, .bot, _ => rfl
  | _, .eq _ _, _ => rfl
  | _, .mem _ _, _ => rfl
  | v, .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasBound, hasBound_eq_false_of_usesVar h.1, hasBound_eq_false_of_usesVar h.2]
  | v, .all x φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasBound, h.1, hasBound_eq_false_of_usesVar h.2]

theorem hasFree_eq_false_of_usesVar : ∀ {v : Nat} {φ : FOFormula},
    φ.usesVar v = false → φ.hasFree v = false
  | _, .bot, _ => rfl
  | _, .eq _ _, h => h
  | _, .mem _ _, h => h
  | v, .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasFree, hasFree_eq_false_of_usesVar h.1, hasFree_eq_false_of_usesVar h.2]
  | v, .all x φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [hasFree, hasFree_eq_false_of_usesVar h.2]

theorem hasBound_subst (v x y : Nat) : ∀ (φ : FOFormula), (φ.subst x y).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .imp φ ψ => by simp [subst, hasBound, hasBound_subst v x y φ, hasBound_subst v x y ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]
    else
      rw [ite_eq_right hzx]; simp [hasBound, hasBound_subst v x y φ]

theorem hasFree_subst_ne {v x y : Nat} (hvx : v ≠ x) (hvy : v ≠ y) :
    ∀ (φ : FOFormula), (φ.subst x y).hasFree v = φ.hasFree v
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree]
    have ha : natEq v (if a = x then y else a) = natEq v a := by
      if hax : a = x then subst hax; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hax]
    have hb : natEq v (if b = x then y else b) = natEq v b := by
      if hbx : b = x then subst hbx; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hbx]
    rw [ha, hb]
  | .mem a b => by
    simp only [subst, hasFree]
    have ha : natEq v (if a = x then y else a) = natEq v a := by
      if hax : a = x then subst hax; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hax]
    have hb : natEq v (if b = x then y else b) = natEq v b := by
      if hbx : b = x then subst hbx; simp [natEq_false_of_ne hvx, natEq_false_of_ne hvy]
      else rw [ite_eq_right hbx]
    rw [ha, hb]
  | .imp φ ψ => by simp [subst, hasFree, hasFree_subst_ne hvx hvy φ, hasFree_subst_ne hvx hvy ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then rw [ite_eq_left hzx]
    else rw [ite_eq_right hzx]; simp [hasFree, hasFree_subst_ne hvx hvy φ]

theorem hasFree_subst_self_false {x y : Nat} (hxy : x ≠ y) :
    ∀ (φ : FOFormula), (φ.subst x y).hasFree x = false
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .mem a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .imp φ ψ => by
    simp [subst, hasFree, hasFree_subst_self_false hxy φ, hasFree_subst_self_false hxy ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]; subst hzx; simp [hasFree]
    else
      rw [ite_eq_right hzx]; simp [hasFree, hasFree_subst_self_false hxy φ]

theorem usesVar_subst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ (φ : FOFormula), φ.hasBound x = false → (φ.subst x y).usesVar x = false
  | .bot, _ => rfl
  | .eq a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .mem a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if h : a = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
    · if h : b = x then rw [ite_eq_left h]; exact hxy else rw [ite_eq_right h]; exact Ne.symm h
  | .imp φ ψ, h => by
    simp only [hasBound, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_self hxy φ h.1, usesVar_subst_self hxy ψ h.2]
  | .all z φ, h => by
    simp only [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, ite_eq_right (Ne.symm h.1), usesVar, natEq_false_of_ne h.1,
      usesVar_subst_self hxy φ h.2, Bool.or_false]

theorem usesVar_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ (φ : FOFormula), φ.usesVar v = false → (φ.subst x y).usesVar v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if ha : a = x then rw [ite_eq_left ha]; exact hvy else rw [ite_eq_right ha]; exact h.1
    · if hb : b = x then rw [ite_eq_left hb]; exact hvy else rw [ite_eq_right hb]; exact h.2
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff, natEq_eq_false]
    constructor
    · if ha : a = x then rw [ite_eq_left ha]; exact hvy else rw [ite_eq_right ha]; exact h.1
    · if hb : b = x then rw [ite_eq_left hb]; exact hvy else rw [ite_eq_right hb]; exact h.2
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_ne hvy φ h.1, usesVar_subst_ne hvy ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    if hzx : z = x then
      rw [ite_eq_left hzx]; simp [usesVar, natEq_false_of_ne h.1, h.2]
    else
      rw [ite_eq_right hzx]; simp [usesVar, natEq_false_of_ne h.1, usesVar_subst_ne hvy φ h.2]

theorem subst_self (x : Nat) : ∀ (φ : FOFormula), φ.subst x x = φ
  | .bot => rfl
  | .eq a b => by
    simp only [subst]
    have ha : (if a = x then x else a) = a := by
      if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    have hb : (if b = x then x else b) = b := by
      if h : b = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    rw [ha, hb]
  | .mem a b => by
    simp only [subst]
    have ha : (if a = x then x else a) = a := by
      if h : a = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    have hb : (if b = x then x else b) = b := by
      if h : b = x then rw [ite_eq_left h, h] else rw [ite_eq_right h]
    rw [ha, hb]
  | .imp φ ψ => by simp [subst, subst_self x φ, subst_self x ψ]
  | .all z φ => by
    simp only [subst]
    if hzx : z = x then rw [ite_eq_left hzx] else rw [ite_eq_right hzx, subst_self x φ]

theorem subst_noop {x y : Nat} : ∀ (φ : FOFormula), φ.usesVar x = false → φ.subst x y = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2)]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_noop φ h.1, subst_noop ψ h.2]
  | .all z φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp [subst, Ne.symm h.1, subst_noop φ h.2]

theorem subst_subst_cancel {x z : Nat} :
    ∀ (φ : FOFormula), φ.usesVar z = false → (φ.subst x z).subst z x = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    have ha : (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1)]
    have hb : (if (if b = x then z else b) = z then x else if b = x then z else b) = b := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2)]
    rw [ha, hb]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    simp only [subst]
    have ha : (if (if a = x then z else a) = z then x else if a = x then z else a) = a := by
      if hax : a = x then rw [ite_eq_left hax, ite_eq_left rfl, hax]
      else rw [ite_eq_right hax, ite_eq_right (Ne.symm h.1)]
    have hb : (if (if b = x then z else b) = z then x else if b = x then z else b) = b := by
      if hbx : b = x then rw [ite_eq_left hbx, ite_eq_left rfl, hbx]
      else rw [ite_eq_right hbx, ite_eq_right (Ne.symm h.2)]
    rw [ha, hb]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_subst_cancel φ h.1, subst_subst_cancel ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false] at h
    if hwx : w = x then
      subst hwx
      simp [subst, Ne.symm h.1, subst_noop φ h.2]
    else
      simp [subst, hwx, Ne.symm h.1, subst_subst_cancel φ h.2]

theorem renameBinders_snd_ge : ∀ (φ : FOFormula) (B : Nat), B ≤ (renameBinders φ B).2
  | .bot, _ => Nat.le_refl _
  | .eq _ _, _ => Nat.le_refl _
  | .mem _ _, _ => Nat.le_refl _
  | .imp φ ψ, B =>
    Nat.le_trans (renameBinders_snd_ge φ B) (renameBinders_snd_ge ψ (renameBinders φ B).2)
  | .all x φ, B => by
    simp only [renameBinders]
    have h1 : B ≤ max B (max (x + 1) φ.freshVar) := Nat.le_max_left _ _
    have h2 := renameBinders_snd_ge φ (max B (max (x + 1) φ.freshVar))
    omega

theorem renameBinders_hasBound_false : ∀ (φ : FOFormula) (B v : Nat),
    v < B → (renameBinders φ B).1.hasBound v = false
  | .bot, _, _, _ => rfl
  | .eq _ _, _, _, _ => rfl
  | .mem _ _, _, _, _ => rfl
  | .imp φ ψ, B, v, hv => by
    simp only [renameBinders, hasBound]
    have h1 := renameBinders_hasBound_false φ B v hv
    have h2 := renameBinders_hasBound_false ψ (renameBinders φ B).2 v
      (Nat.lt_of_lt_of_le hv (renameBinders_snd_ge φ B))
    simp [h1, h2]
  | .all x φ, B, v, hv => by
    simp only [renameBinders, hasBound]
    have hB : B ≤ max B (max (x + 1) φ.freshVar) := Nat.le_max_left _ _
    have h1 := renameBinders_hasBound_false φ (max B (max (x + 1) φ.freshVar)) v
      (Nat.lt_of_lt_of_le hv hB)
    have h2 := renameBinders_snd_ge φ (max B (max (x + 1) φ.freshVar))
    have hne : v ≠ max (renameBinders φ (max B (max (x + 1) φ.freshVar))).2
        (max (x + 1) (renameBinders φ (max B (max (x + 1) φ.freshVar))).1.freshVar) := by omega
    simp [natEq_false_of_ne hne, hasBound_subst, h1]

theorem renameBinders_hasFree : ∀ (φ : FOFormula) (B v : Nat),
    (renameBinders φ B).1.hasFree v = φ.hasFree v
  | .bot, _, _ => rfl
  | .eq _ _, _, _ => rfl
  | .mem _ _, _, _ => rfl
  | .imp φ ψ, B, v => by
    simp [renameBinders, hasFree, renameBinders_hasFree φ B v,
      renameBinders_hasFree ψ (renameBinders φ B).2 v]
  | .all x φ, B, v => by
    simp only [renameBinders, hasFree]
    let B' := max B (max (x + 1) φ.freshVar)
    let r := renameBinders φ B'
    let y := max r.2 (max (x + 1) r.1.freshVar)
    have hB2 : B' ≤ r.2 := renameBinders_snd_ge φ B'
    have h_ih : r.1.hasFree v = φ.hasFree v := renameBinders_hasFree φ B' v
    change (!natEq v y && (r.1.subst x y).hasFree v) = (!natEq v x && φ.hasFree v)
    if hvy : v = y then
      subst hvy
      have hne_yx : y ≠ x := by omega
      have hfy_φ : φ.hasFree y = false :=
        hasFree_eq_false_of_usesVar (usesVar_of_ge_freshVar φ (by omega))
      simp [natEq_false_of_ne hne_yx, hfy_φ]
    else if hvx : v = x then
      subst hvx
      have hxy : v ≠ y := hvy
      simp [hasFree_subst_self_false hxy]
    else
      simp [natEq_false_of_ne hvy, natEq_false_of_ne hvx, hasFree_subst_ne hvx hvy, h_ih]

theorem freshAlpha_hasBound_false (B v : Nat) (φ : FOFormula) (hv : v < B) :
    (freshAlpha B φ).hasBound v = false :=
  renameBinders_hasBound_false φ B v hv

theorem freshAlpha_hasFree (B v : Nat) (φ : FOFormula) :
    (freshAlpha B φ).hasFree v = φ.hasFree v :=
  renameBinders_hasFree φ B v

theorem freshAlpha_usesVar_false (B v : Nat) (φ : FOFormula) (hv : v < B)
    (hf : φ.hasFree v = false) : (freshAlpha B φ).usesVar v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, freshAlpha_hasFree, hf, freshAlpha_hasBound_false B v φ hv]
  rfl


abbrev top : FOFormula := .imp .bot .bot

abbrev ne (x y : Nat) : FOFormula := .not (.eq x y)

def relativize (P : Nat → FOFormula) : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .imp φ ψ => .imp (φ.relativize P) (ψ.relativize P)
  | .all x φ => .all x (.imp (P x) (φ.relativize P))

def interp (EqF MemF : Nat → Nat → FOFormula) : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => EqF x y
  | .mem x y => MemF x y
  | .imp φ ψ => .imp (φ.interp EqF MemF) (ψ.interp EqF MemF)
  | .all x φ => .all x (φ.interp EqF MemF)

end FOFormula

end OpenTuring.ClassicalProof.Named
