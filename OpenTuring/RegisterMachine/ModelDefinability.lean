/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.RegisterMachine.ModelReachability
public import OpenTuring.Arithmetic.RegisterDefinability

/-! Arithmetic definability of coded register states, steps, and reachability. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.ModelDefinability

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.FirstOrder

variable {A : Type} [L_arith.Structure A]

theorem definable2_exists_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∃ a ∈ xs, R a x y) :=
  FiniteDefinable.exists_mem xs hR

theorem definable2_forall_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∀ a ∈ xs, R a x y) :=
  FiniteDefinable.forall_mem xs hR

theorem definable1_exists_mem {α : Type*} (xs : List α) {P : α → A → Prop}
    (hP : ∀ a ∈ xs, Definable1 A (P a)) :
    Definable1 A (fun x => ∃ a ∈ xs, P a x) :=
  FiniteDefinable.exists_mem xs hP

theorem pa_definableFun1_packFinA (hPA : A ⊨ PA) {n : ℕ} {f : Fin n → A → A}
    (hf : ∀ i, DefinableFun1 A (f i)) :
    DefinableFun1 A (fun x => packFinA A (fun i => f i x)) :=
  OpenTuring.Arithmetic.RegisterDefinability.pack hPA (regs := fun args i => f i (args 0)) hf

end OpenTuring.RegisterMachine.ModelDefinability
