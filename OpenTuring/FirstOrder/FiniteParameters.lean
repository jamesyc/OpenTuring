/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import Mathlib.ModelTheory.Semantics

/-! Finite parameter vectors and reindexing of first-order formulas. -/

@[expose] public section
namespace OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language

namespace ParameterVector

theorem snoc_apply' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (i : Fin (n + 1)) :
    (Fin.snoc xs a : Fin (n + 1) → A) i = if h : i.val < n then xs ⟨i.val, h⟩ else a := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [j.isLt]

theorem snoc_lt {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k < n) (hk1 : k < n + 1 := Nat.lt_succ_of_lt hk) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = xs ⟨k, hk⟩ := by
  simp [snoc_apply', hk]

theorem snoc_eq {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k = n) (hk1 : k < n + 1 := hk ▸ Nat.lt_succ_self n) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = a := by
  subst hk; exact Fin.snoc_last (α := fun _ => A) a xs

end ParameterVector

open ParameterVector

/-- Reindex bound variables of a `BoundedFormula` along `f : Fin m → Fin n`. -/
def reindex {L : Language} {α : Type*} :
    {m n : ℕ} → (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts => .rel R (fun i => (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ ψ => .imp (reindex f φ) (reindex f ψ)
  | _, n, f, .all φ => .all (reindex (Fin.lastCases (Fin.last n) fun i => (f i).castSucc) φ)

private theorem elim_comp_map {α M : Type*} {m n : ℕ}
    (f : Fin m → Fin n) (v : α → M) (xs : Fin n → M) :
    Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
  funext s; rcases s with _ | _ <;> rfl

theorem realize_reindex {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin n → M) :
    (reindex f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing n with
  | falsum => simp [reindex, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | rel R ts =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | imp φ ψ ih1 ih2 => simp [reindex, ih1, ih2]
  | all φ ih =>
    simp only [reindex, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [ih]
    have heq : Fin.snoc xs a ∘ Fin.lastCases (Fin.last n) (fun i => (f i).castSucc) =
        Fin.snoc (xs ∘ f) a := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [heq]

end OpenTuring.FirstOrder
