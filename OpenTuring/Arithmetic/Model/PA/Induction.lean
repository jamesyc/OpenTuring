/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Axioms
public import OpenTuring.Arithmetic.Model.Definability

/-! Induction in a PA model for arbitrary first-order definable predicates. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language

theorem pa_induction {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {P : A → Prop}
    (hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0)))
    (h0 : P (zeroA A)) (hs : ∀ x : A, P x → P (succA A x)) : ∀ x : A, P x := by
  rcases hP with ⟨k, ps, φ, hφ'⟩
  have hφ (x : A) : P x ↔ φ.Realize default (Fin.snoc ps x) := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using hφ' ![x]
  intro x
  rw [hφ x]
  exact induction_of_model hPA k φ trivial ps ((hφ (zeroA A)).mp h0)
    (fun y hy => (hφ (succA A y)).mp (hs y ((hφ y).mpr hy))) x

end OpenTuring.Arithmetic.Model
