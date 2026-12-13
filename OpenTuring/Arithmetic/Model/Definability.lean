/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.FirstOrder.Definability
public import OpenTuring.Arithmetic.Model.Semantics

/-! Definability of the arithmetic language's primitive operations and order relations.
The finite-parameter closure calculus is owned by `OpenTuring.FirstOrder.Definability`. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder

variable {A : Type*} [L_arith.Structure A]

theorem definable_succ : FiniteDefinableFunction L_arith A (fun xs : Fin 1 → A => succA A (xs 0)) :=
  ⟨0, Fin.elim0, eqFA (tSucc (bvarA 0)) (bvarA 1), fun xs => by
    simp [Fin.init_def]⟩

theorem definable_add : FiniteDefinableFunction L_arith A (fun xs : Fin 2 → A => addA A (xs 0) (xs 1)) :=
  ⟨0, Fin.elim0, eqFA (tAdd (bvarA 0) (bvarA 1)) (bvarA 2), fun xs => by
    simp [Fin.init_def]⟩

theorem definable_mul : FiniteDefinableFunction L_arith A (fun xs : Fin 2 → A => mulA A (xs 0) (xs 1)) :=
  ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (bvarA 1)) (bvarA 2), fun xs => by
    simp [Fin.init_def]⟩

theorem definable_le : FiniteDefinable L_arith A (fun xs : Fin 2 → A => leA A (xs 0) (xs 1)) :=
  ⟨0, Fin.elim0, .ex (eqFA (tAdd (bvarA 0) (bvarA 2)) (bvarA 1)), fun xs => by
    simp [leA, ParameterVector.snoc_apply']⟩

theorem definable_lt : FiniteDefinable L_arith A (fun xs : Fin 2 → A => ltA A (xs 0) (xs 1)) :=
  ⟨0, Fin.elim0, .ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 2))) (bvarA 1)), fun xs => by
    simp [ltA, ParameterVector.snoc_apply']⟩

end OpenTuring.Arithmetic.Model
