/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.Formula

/-! Named formulas expanded by predicate placeholders with finite argument lists. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.ClassicalProof.Named

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

/-- First-order formula with schematic predicate atoms `.pred p xs` (`2 ≤ xs.length`). -/
inductive FOFormulaP : Type where
  | bot : FOFormulaP
  | eq (x y : Nat) : FOFormulaP
  | mem (x y : Nat) : FOFormulaP
  | pred (p : Nat) (xs : List Nat) (hok : 2 ≤ xs.length := by decide) : FOFormulaP
  | imp (φ ψ : FOFormulaP) : FOFormulaP
  | all (x : Nat) (φ : FOFormulaP) : FOFormulaP

namespace FOFormulaP

def not (φ : FOFormulaP) : FOFormulaP := .imp φ .bot
def or (φ ψ : FOFormulaP) : FOFormulaP := .imp (.not φ) ψ
def and (φ ψ : FOFormulaP) : FOFormulaP := .not (.imp φ (.not ψ))
def iff (φ ψ : FOFormulaP) : FOFormulaP := .and (.imp φ ψ) (.imp ψ φ)
def ex (x : Nat) (φ : FOFormulaP) : FOFormulaP := .not (.all x (.not φ))

def listUsesVar (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => natEq v x || listUsesVar v xs

@[simp] theorem listUsesVar_nil (v : Nat) : listUsesVar v [] = false := rfl
@[simp] theorem listUsesVar_cons (v x : Nat) (xs : List Nat) :
    listUsesVar v (x :: xs) = (natEq v x || listUsesVar v xs) := rfl

def usesVar (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .pred _ xs _ => listUsesVar v xs
  | .imp φ ψ => usesVar v φ || usesVar v ψ
  | .all x φ => natEq v x || usesVar v φ

def hasFree (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq x y => natEq v x || natEq v y
  | .mem x y => natEq v x || natEq v y
  | .pred _ xs _ => listUsesVar v xs
  | .imp φ ψ => hasFree v φ || hasFree v ψ
  | .all x φ => !natEq v x && hasFree v φ

def hasBound (v : Nat) : FOFormulaP → Bool
  | .bot => false
  | .eq _ _ => false
  | .mem _ _ => false
  | .pred _ _ _ => false
  | .imp φ ψ => hasBound v φ || hasBound v ψ
  | .all x φ => natEq v x || hasBound v φ

def listFreshVar : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (listFreshVar xs)

def freshVar : FOFormulaP → Nat
  | .bot => 0
  | .eq x y => max (x + 1) (y + 1)
  | .mem x y => max (x + 1) (y + 1)
  | .pred _ xs _ => listFreshVar xs
  | .imp φ ψ => max (freshVar φ) (freshVar ψ)
  | .all x φ => max (x + 1) (freshVar φ)

def listSubst (x y : Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => (if v = x then y else v) :: listSubst x y vs

@[simp] theorem listSubst_nil (x y : Nat) : listSubst x y [] = [] := rfl
@[simp] theorem listSubst_cons (x y v : Nat) (vs : List Nat) :
    listSubst x y (v :: vs) = (if v = x then y else v) :: listSubst x y vs := rfl

@[simp] theorem listSubst_append (x y : Nat) (a b : List Nat) :
    listSubst x y (a ++ b) = listSubst x y a ++ listSubst x y b := by
  induction a with
  | nil => rfl
  | cons v vs ih => simp [listSubst, ih]

@[simp] theorem listSubst_length (x y : Nat) (xs : List Nat) :
    (listSubst x y xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listSubst, ih]

def subst (x y : Nat) : FOFormulaP → FOFormulaP
  | .bot => .bot
  | .eq a b => .eq (if a = x then y else a) (if b = x then y else b)
  | .mem a b => .mem (if a = x then y else a) (if b = x then y else b)
  | .pred p xs hok => .pred p (listSubst x y xs) (by rw [listSubst_length]; exact hok)
  | .imp φ ψ => .imp (subst x y φ) (subst x y ψ)
  | .all w φ => if w = x then .all w φ else .all w (subst x y φ)

def predLenOK : FOFormulaP → Bool
  | .bot => true
  | .eq _ _ => true
  | .mem _ _ => true
  | .pred _ xs _ => decide (2 ≤ xs.length)
  | .imp φ ψ => predLenOK φ && predLenOK ψ
  | .all _ φ => predLenOK φ

theorem predLenOK_always : ∀ φ : FOFormulaP, φ.predLenOK = true
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ _ hok => decide_eq_true hok
  | .imp φ ψ => by simp [predLenOK, predLenOK_always φ, predLenOK_always ψ]
  | .all _ φ => predLenOK_always φ

def freshCtx (x : Nat) : List FOFormulaP → Bool
  | [] => true
  | ψ :: Γ => !ψ.hasFree x && freshCtx x Γ

def ctxFreshVar : List FOFormulaP → Nat
  | [] => 0
  | ψ :: Γ => max ψ.freshVar (ctxFreshVar Γ)

def ctxPredLenOK : List FOFormulaP → Bool
  | [] => true
  | ψ :: Γ => ψ.predLenOK && ctxPredLenOK Γ

theorem ctxPredLenOK_always : ∀ Γ : List FOFormulaP, ctxPredLenOK Γ = true
  | [] => rfl
  | ψ :: Γ => by simp [ctxPredLenOK, predLenOK_always ψ, ctxPredLenOK_always Γ]

/-! ### Syntactic Lemmas -/

@[simp] theorem natEq_eq_true_iff {a b : Nat} : natEq a b = true ↔ a = b := natEq_eq_true

theorem natEq_eq_false_iff {a b : Nat} : natEq a b = false ↔ a ≠ b := by
  unfold natEq
  by_cases h : a = b
  · rw [ite_eq_left h]; exact ⟨fun hc => Bool.noConfusion hc, fun hn => absurd h hn⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

@[simp] theorem natEq_false_of_ne' {a b : Nat} (h : a ≠ b) : natEq a b = false :=
  natEq_eq_false_iff.mpr h

theorem natEq_comm (a b : Nat) : natEq a b = natEq b a := by
  by_cases h : a = b
  · subst h; rfl
  · simp [natEq_false_of_ne' h, natEq_false_of_ne' (Ne.symm h)]

theorem usesVar_eq_hasFree_or_hasBound (v : Nat) :
    ∀ φ : FOFormulaP, φ.usesVar v = (φ.hasFree v || φ.hasBound v)
  | .bot => rfl
  | .eq _ _ => by simp [usesVar, hasFree, hasBound]
  | .mem _ _ => by simp [usesVar, hasFree, hasBound]
  | .pred _ _ _ => by simp [usesVar, hasFree, hasBound]
  | .imp φ ψ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ,
      usesVar_eq_hasFree_or_hasBound v ψ]
    cases φ.hasFree v <;> cases φ.hasBound v <;> cases ψ.hasFree v <;> cases ψ.hasBound v <;> rfl
  | .all x φ => by
    simp only [usesVar, hasFree, hasBound, usesVar_eq_hasFree_or_hasBound v φ]
    cases natEq v x <;> cases φ.hasFree v <;> cases φ.hasBound v <;> rfl

theorem hasBound_eq_false_of_usesVar {v : Nat} {φ : FOFormulaP} (h : φ.usesVar v = false) :
    φ.hasBound v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, Bool.or_eq_false_iff] at h
  exact h.2

theorem hasFree_eq_false_of_usesVar {v : Nat} {φ : FOFormulaP} (h : φ.usesVar v = false) :
    φ.hasFree v = false := by
  rw [usesVar_eq_hasFree_or_hasBound, Bool.or_eq_false_iff] at h
  exact h.1

theorem listUsesVar_of_ge_listFreshVar {v : Nat} :
    ∀ xs : List Nat, listFreshVar xs ≤ v → listUsesVar v xs = false
  | [], _ => rfl
  | x :: xs, hv => by
    simp only [listFreshVar, Nat.max_le] at hv
    simp only [listUsesVar_cons, Bool.or_eq_false_iff]
    exact ⟨natEq_false_of_ne' (by omega), listUsesVar_of_ge_listFreshVar xs hv.2⟩

theorem usesVar_of_ge_freshVar {v : Nat} :
    ∀ φ : FOFormulaP, φ.freshVar ≤ v → φ.usesVar v = false
  | .bot, _ => rfl
  | .eq a b, hv => by
    simp only [freshVar, Nat.max_le] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ a), natEq_false_of_ne' (by omega : v ≠ b)]
  | .mem a b, hv => by
    simp only [freshVar, Nat.max_le] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ a), natEq_false_of_ne' (by omega : v ≠ b)]
  | .pred _ xs _, hv => listUsesVar_of_ge_listFreshVar xs hv
  | .imp φ ψ, hv => by
    simp only [freshVar, Nat.max_le] at hv
    simp [usesVar, usesVar_of_ge_freshVar φ hv.1, usesVar_of_ge_freshVar ψ hv.2]
  | .all x φ, hv => by
    simp only [freshVar, Nat.max_le] at hv
    simp [usesVar, natEq_false_of_ne' (by omega : v ≠ x), usesVar_of_ge_freshVar φ hv.2]

theorem hasBound_subst (v x y : Nat) : ∀ φ : FOFormulaP, (φ.subst x y).hasBound v = φ.hasBound v
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ _ _ => rfl
  | .imp φ ψ => by simp [subst, hasBound, hasBound_subst v x y φ, hasBound_subst v x y ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · simp [subst, hwx, hasBound]
    · simp [subst, hwx, hasBound, hasBound_subst v x y φ]

theorem listUsesVar_listSubst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ xs : List Nat, listUsesVar v xs = false → listUsesVar v (listSubst x y xs) = false
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [listSubst_cons, listUsesVar_cons, Bool.or_eq_false_iff]
    refine ⟨?_, listUsesVar_listSubst_ne hvy xs h.2⟩
    by_cases hax : a = x
    · simp [hax, natEq_false_of_ne' hvy]
    · simp [hax, natEq_false_of_ne' h.1]

theorem usesVar_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ φ : FOFormulaP, φ.usesVar v = false → (φ.subst x y).usesVar v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .pred _ xs _, h => listUsesVar_listSubst_ne hvy xs h
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_ne hvy φ h.1, usesVar_subst_ne hvy ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    by_cases hwx : w = x
    · subst hwx; simp [subst, usesVar, natEq_false_of_ne' h.1, h.2]
    · simp [subst, hwx, usesVar, natEq_false_of_ne' h.1, usesVar_subst_ne hvy φ h.2]

theorem listUsesVar_listSubst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ xs : List Nat, listUsesVar x (listSubst x y xs) = false
  | [] => rfl
  | a :: xs => by
    simp only [listSubst_cons, listUsesVar_cons, Bool.or_eq_false_iff]
    refine ⟨?_, listUsesVar_listSubst_self hxy xs⟩
    by_cases hax : a = x
    · subst hax; simp [natEq_false_of_ne' hxy]
    · simp [hax, natEq_false_of_ne' (Ne.symm hax)]

theorem usesVar_subst_self {x y : Nat} (hxy : x ≠ y) :
    ∀ φ : FOFormulaP, φ.hasBound x = false → (φ.subst x y).usesVar x = false
  | .bot, _ => rfl
  | .eq a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .mem a b, _ => by
    simp only [subst, usesVar, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .pred _ xs _, _ => listUsesVar_listSubst_self hxy xs
  | .imp φ ψ, h => by
    simp only [hasBound, Bool.or_eq_false_iff] at h
    simp [subst, usesVar, usesVar_subst_self hxy φ h.1, usesVar_subst_self hxy ψ h.2]
  | .all w φ, h => by
    simp only [hasBound, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, usesVar, natEq_false_of_ne' h.1, usesVar_subst_self hxy φ h.2]

theorem hasFree_subst_ne {v x y : Nat} (hvy : v ≠ y) :
    ∀ φ : FOFormulaP, φ.hasFree v = false → (φ.subst x y).hasFree v = false
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .mem a b, h => by
    simp only [hasFree, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x <;> simp [hax, natEq_false_of_ne' hvy, natEq_false_of_ne' h.1]
    · by_cases hbx : b = x <;> simp [hbx, natEq_false_of_ne' hvy, natEq_false_of_ne' h.2]
  | .pred _ xs _, h => listUsesVar_listSubst_ne hvy xs h
  | .imp φ ψ, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp [subst, hasFree, hasFree_subst_ne hvy φ h.1, hasFree_subst_ne hvy ψ h.2]
  | .all w φ, h => by
    by_cases hvw : v = w
    · subst hvw
      by_cases hvx : v = x <;> simp [subst, hvx, hasFree]
    · simp only [hasFree, natEq_false_of_ne' hvw, Bool.not_false, Bool.true_and] at h
      by_cases hwx : w = x <;>
        simp [subst, hwx, hasFree, natEq_false_of_ne' hvw, hasFree_subst_ne hvy φ h, h]

theorem hasFree_subst_self_false {x y : Nat} (hxy : x ≠ y) :
    ∀ φ : FOFormulaP, (φ.subst x y).hasFree x = false
  | .bot => rfl
  | .eq a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .mem a b => by
    simp only [subst, hasFree, Bool.or_eq_false_iff]
    constructor
    · by_cases hax : a = x
      · subst hax; simp [natEq_false_of_ne' hxy]
      · simp [hax, natEq_false_of_ne' (Ne.symm hax)]
    · by_cases hbx : b = x
      · subst hbx; simp [natEq_false_of_ne' hxy]
      · simp [hbx, natEq_false_of_ne' (Ne.symm hbx)]
  | .pred _ xs _ => listUsesVar_listSubst_self hxy xs
  | .imp φ ψ =>
    by simp [subst, hasFree, hasFree_subst_self_false hxy φ, hasFree_subst_self_false hxy ψ]
  | .all w φ => by
    by_cases hwx : w = x
    · simp [subst, hwx, hasFree]
    · simp [subst, hwx, hasFree, natEq_false_of_ne' (Ne.symm hwx), hasFree_subst_self_false hxy φ]

theorem listSubst_noop {x y : Nat} :
    ∀ xs : List Nat, listUsesVar x xs = false → listSubst x y xs = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [listSubst_cons, Ne.symm h.1, listSubst_noop xs h.2]

theorem subst_noop {x y : Nat} : ∀ φ : FOFormulaP, φ.usesVar x = false → φ.subst x y = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, Ne.symm h.2]
  | .pred p xs _, h => by simp [subst, listSubst_noop xs h]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_noop φ h.1, subst_noop ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp [subst, Ne.symm h.1, subst_noop φ h.2]

theorem listSubst_self (x : Nat) : ∀ xs : List Nat, listSubst x x xs = xs
  | [] => rfl
  | a :: xs => by
    by_cases h : a = x <;> simp [listSubst_cons, h, listSubst_self x xs]

@[simp] theorem subst_self (x : Nat) : ∀ φ : FOFormulaP, φ.subst x x = φ
  | .bot => rfl
  | .eq a b => by by_cases ha : a = x <;> by_cases hb : b = x <;> simp [subst, ha, hb]
  | .mem a b => by by_cases ha : a = x <;> by_cases hb : b = x <;> simp [subst, ha, hb]
  | .pred p xs _ => by simp [subst, listSubst_self x xs]
  | .imp φ ψ => by simp [subst, subst_self x φ, subst_self x ψ]
  | .all w φ => by by_cases hw : w = x <;> simp [subst, hw, subst_self x φ]

theorem listSubst_subst_cancel {x y : Nat} :
    ∀ xs : List Nat, listUsesVar y xs = false → listSubst y x (listSubst x y xs) = xs
  | [], _ => rfl
  | a :: xs, h => by
    simp only [listUsesVar_cons, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    simp only [listSubst_cons]
    have ha : (if (if a = x then y else a) = y then x else (if a = x then y else a)) = a := by
      by_cases hax : a = x
      · simp [hax]
      · simp [hax, Ne.symm h.1]
    rw [ha, listSubst_subst_cancel xs h.2]

theorem subst_subst_cancel {x y : Nat} :
    ∀ φ : FOFormulaP, φ.usesVar y = false → (φ.subst x y).subst y x = φ
  | .bot, _ => rfl
  | .eq a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    have key : ∀ c,
      y ≠ c → (if (if c = x then y else c) = y then x else (if c = x then y else c)) = c := by
      intro c hc; by_cases hcx : c = x <;> simp [hcx, Ne.symm hc]
    simp only [subst]; rw [key a h.1, key b h.2]
  | .mem a b, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    have key : ∀ c,
      y ≠ c → (if (if c = x then y else c) = y then x else (if c = x then y else c)) = c := by
      intro c hc; by_cases hcx : c = x <;> simp [hcx, Ne.symm hc]
    simp only [subst]; rw [key a h.1, key b h.2]
  | .pred p xs _, h => by simp [subst, listSubst_subst_cancel xs h]
  | .imp φ ψ, h => by
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [subst, subst_subst_cancel φ h.1, subst_subst_cancel ψ h.2]
  | .all w φ, h => by
    simp only [usesVar, Bool.or_eq_false_iff, natEq_eq_false_iff] at h
    by_cases hwx : w = x
    · simp [subst, hwx, subst_noop φ h.2]
    · simp [subst, hwx, Ne.symm h.1, subst_subst_cancel φ h.2]

theorem listFreshVar_listSubst_le {x y : Nat} :
    ∀ xs : List Nat, listFreshVar (listSubst x y xs) ≤ max (y + 1) (listFreshVar xs)
  | [] => by simp [listFreshVar]
  | a :: xs => by
    have ih := listFreshVar_listSubst_le (x := x) (y := y) xs
    simp only [listSubst_cons, listFreshVar]
    by_cases hax : a = x <;> simp [hax] <;> omega

theorem freshVar_subst_le {x y : Nat} :
    ∀ φ : FOFormulaP, (φ.subst x y).freshVar ≤ max (y + 1) φ.freshVar
  | .bot => by simp [subst, freshVar]
  | .eq a b => by
    simp only [subst, freshVar]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
  | .mem a b => by
    simp only [subst, freshVar]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
  | .pred _ xs _ => listFreshVar_listSubst_le xs
  | .imp φ ψ => by
    have h1 := freshVar_subst_le (x := x) (y := y) φ
    have h2 := freshVar_subst_le (x := x) (y := y) ψ
    simp only [subst, freshVar]
    omega
  | .all w φ => by
    by_cases hw : w = x
    · simp only [subst, hw, ite_true, freshVar]
      exact Nat.le_max_right _ _
    · have h1 := freshVar_subst_le (x := x) (y := y) φ
      simp only [subst, ite_eq_right hw, freshVar]
      omega

@[simp] theorem predLenOK_subst {x y : Nat} :
    ∀ φ : FOFormulaP, (φ.subst x y).predLenOK = φ.predLenOK
  | .bot => rfl
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .pred _ xs _ => by simp [subst, predLenOK]
  | .imp φ ψ => by simp [subst, predLenOK, predLenOK_subst φ, predLenOK_subst ψ]
  | .all w φ => by by_cases hw : w = x <;> simp [subst, hw, predLenOK, predLenOK_subst φ]

theorem freshCtx_of_forall {x : Nat} :
    ∀ Γ : List FOFormulaP, (∀ ψ ∈ Γ, ψ.hasFree x = false) → freshCtx x Γ = true
  | [], _ => rfl
  | ψ :: Γ, h => by
    have hψ : ψ.hasFree x = false := h ψ (List.Mem.head _)
    have hΓ : freshCtx x Γ = true := freshCtx_of_forall Γ fun χ hχ => h χ (List.Mem.tail _ hχ)
    simp [freshCtx, hψ, hΓ]

theorem freshCtx_forall {x : Nat} :
    ∀ {Γ : List FOFormulaP}, freshCtx x Γ = true → ∀ ψ ∈ Γ, ψ.hasFree x = false
  | [], _, _, h => nomatch h
  | ψ :: Γ, h, χ, hχ => by
    simp only [freshCtx, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases hχ with
    | head => exact h.1
    | tail _ ht => exact freshCtx_forall h.2 χ ht

/-! ### Alpha-Freshening `freshAlpha` -/

def freshAlphaAux (nextB : Nat) : FOFormulaP → FOFormulaP × Nat
  | .bot => (.bot, nextB)
  | .eq x y => (.eq x y, nextB)
  | .mem x y => (.mem x y, nextB)
  | .pred p xs hok => (.pred p xs hok, nextB)
  | .imp φ ψ =>
    let r1 := freshAlphaAux nextB φ
    let r2 := freshAlphaAux r1.2 ψ
    (.imp r1.1 r2.1, r2.2)
  | .all x φ =>
    let r := freshAlphaAux (nextB + 1) φ
    (.all nextB (r.1.subst x nextB), r.2)

def freshAlpha (B : Nat) (φ : FOFormulaP) : FOFormulaP :=
  (freshAlphaAux (max B φ.freshVar) φ).1

theorem freshAlphaAux_mono (B : Nat) : ∀ φ : FOFormulaP, B ≤ (freshAlphaAux B φ).2
  | .bot | .eq _ _ | .mem _ _ | .pred _ _ _ => Nat.le_refl B
  | .imp φ ψ => Nat.le_trans (freshAlphaAux_mono B φ) (freshAlphaAux_mono (freshAlphaAux B φ).2 ψ)
  | .all _ φ => Nat.le_trans (Nat.le_succ B) (freshAlphaAux_mono (B + 1) φ)

theorem freshAlphaAux_hasBound_false (B v : Nat) :
    ∀ φ : FOFormulaP, v < B → (freshAlphaAux B φ).1.hasBound v = false
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .pred _ _ _, _ => rfl
  | .imp φ ψ, hv => by
    have h1 := freshAlphaAux_hasBound_false B v φ hv
    have h2 := freshAlphaAux_hasBound_false (freshAlphaAux B φ).2 v ψ
      (Nat.lt_of_lt_of_le hv (freshAlphaAux_mono B φ))
    simp [freshAlphaAux, hasBound, h1, h2]
  | .all x φ, hv => by
    have h1 := freshAlphaAux_hasBound_false (B + 1) v φ (Nat.lt_succ_of_lt hv)
    simp only [freshAlphaAux, hasBound, Bool.or_eq_false_iff]
    exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), by rw [hasBound_subst]; exact h1⟩

theorem freshAlpha_hasBound_false (B v : Nat) (φ : FOFormulaP) (hv : v < B) :
    (freshAlpha B φ).hasBound v = false :=
  freshAlphaAux_hasBound_false (max B φ.freshVar) v φ (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))

theorem freshAlphaAux_usesVar_false (B v : Nat) :
    ∀ φ : FOFormulaP, v < B → φ.hasFree v = false → (freshAlphaAux B φ).1.usesVar v = false
  | .bot, _, _ => rfl
  | .eq a b, _, h => h
  | .mem a b, _, h => h
  | .pred _ _ _, _, h => h
  | .imp φ ψ, hv, h => by
    simp only [hasFree, Bool.or_eq_false_iff] at h
    have h1 := freshAlphaAux_usesVar_false B v φ hv h.1
    have h2 := freshAlphaAux_usesVar_false (freshAlphaAux B φ).2 v ψ
      (Nat.lt_of_lt_of_le hv (freshAlphaAux_mono B φ)) h.2
    simp [freshAlphaAux, usesVar, h1, h2]
  | .all x φ, hv, h => by
    by_cases hvx : v = x
    · subst hvx
      have ih := freshAlphaAux_hasBound_false (B + 1) v φ (Nat.lt_succ_of_lt hv)
      have huv := usesVar_subst_self (Nat.ne_of_lt hv) (freshAlphaAux (B + 1) φ).1 ih
      simp only [freshAlphaAux, usesVar, Bool.or_eq_false_iff]
      exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), huv⟩
    · simp only [hasFree, natEq_false_of_ne' hvx, Bool.not_false, Bool.true_and] at h
      have h1 := freshAlphaAux_usesVar_false (B + 1) v φ (Nat.lt_succ_of_lt hv) h
      simp only [freshAlphaAux, usesVar, Bool.or_eq_false_iff]
      exact ⟨natEq_false_of_ne' (Nat.ne_of_lt hv), usesVar_subst_ne (Nat.ne_of_lt hv) _ h1⟩

theorem freshAlpha_usesVar_false (B v : Nat) (φ : FOFormulaP) (hv : v < B)
    (hf : φ.hasFree v = false) : (freshAlpha B φ).usesVar v = false :=
  freshAlphaAux_usesVar_false (max B φ.freshVar) v φ (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))
    hf

end FOFormulaP

end OpenTuring.Theory.ZF.ORear.Internal.Hull
