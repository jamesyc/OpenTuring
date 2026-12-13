/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Coding

/-! Splicing coded sequences inside arbitrary PA models, including nonstandard codes and lengths. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Splice a bounded prefix and a shifted bounded sequence. The offset may equal the prefix's
last index when the two entries agree, or may leave any gap after it. -/
theorem pa_beta_splice (k₁ a₁ b₁ k₂ a₂ b₂ offset : A)
    (ordered : leA A k₁ offset)
    (agree : k₁ = offset → betaA A a₁ b₁ k₁ = betaA A a₂ b₂ (zeroA A)) :
    ∃ a b : A,
      (∀ i, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j, leA A j k₂ → betaA A a b (addA A offset j) = betaA A a₂ b₂ j) := by
  have prefixDefined : FiniteDefinable L_arith A (fun xs : Fin 3 → A =>
      ∀ i, leA A i k₁ → betaA A (xs 1) (xs 2) i = betaA A a₁ b₁ i) :=
    FiniteDefinable.all
      ((definable_le.app₂ (.proj 3) (.const k₁)).imp
        ((pa_definable_beta hPA (.proj 1) (.proj 2) (.proj 3)).eq
          (pa_definable_beta hPA (.const a₁) (.const b₁) (.proj 3))))
  have suffix : FiniteDefinable L_arith A (fun xs : Fin 3 → A =>
      ∀ j, leA A j (xs 0) →
        betaA A (xs 1) (xs 2) (addA A offset j) = betaA A a₂ b₂ j) :=
    FiniteDefinable.all
      ((definable_le.app₂ (.proj 3) (.proj 0)).imp
        ((pa_definable_beta hPA (.proj 1) (.proj 2)
          (definable_add.app₂ (.const offset) (.proj 3))).eq
          (pa_definable_beta hPA (.const a₂) (.const b₂) (.proj 3))))
  have defined : FiniteDefinable L_arith A (fun xs : Fin 1 → A => ∃ a b,
      (∀ i, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j, leA A j (xs 0) → betaA A a b (addA A offset j) = betaA A a₂ b₂ j)) :=
    FiniteDefinable.ex (FiniteDefinable.ex (prefixDefined.and suffix))
  refine pa_induction hPA (P := fun m => ∃ a b,
    (∀ i, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
    (∀ j, leA A j m → betaA A a b (addA A offset j) = betaA A a₂ b₂ j))
    defined ?_ ?_ k₂
  · by_cases same : k₁ = offset
    · refine ⟨a₁, b₁, fun _ _ => rfl, fun j hj => ?_⟩
      rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), (basicLaws_of_model hPA).add_zero,
        ← same, agree same]
    · obtain ⟨a, b, preserved, last⟩ := pa_beta_extend hPA a₁ b₁ offset (betaA A a₂ b₂ (zeroA A))
      have before : ltA A k₁ offset := (pa_lt_iff_le_and_ne hPA).mpr ⟨ordered, same⟩
      refine ⟨a, b, fun i hi => preserved i (pa_lt_of_le_of_lt hPA hi before), fun j hj => ?_⟩
      rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), (basicLaws_of_model hPA).add_zero, last]
  · rintro m ⟨a, b, first, rest⟩
    obtain ⟨a', b', unchanged, last⟩ :=
      pa_beta_extend hPA a b (addA A offset (succA A m)) (betaA A a₂ b₂ (succA A m))
    refine ⟨a', b', fun i hi => ?_, fun j hj => ?_⟩
    · have before : ltA A i (addA A offset (succA A m)) := by
        obtain ⟨d, hd⟩ := pa_le_trans hPA hi ordered
        refine ⟨addA A d m, ?_⟩
        rw [← (basicLaws_of_model hPA).add_succ, ← pa_add_assoc hPA, hd,
          (basicLaws_of_model hPA).add_succ]
      exact (unchanged i before).trans (first i hi)
    · rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with previous | rfl
      · have before : ltA A (addA A offset j) (addA A offset (succA A m)) := by
          obtain ⟨d, hd⟩ := previous
          refine ⟨d, ?_⟩
          rw [← hd, (basicLaws_of_model hPA).add_succ, pa_add_assoc hPA,
            (basicLaws_of_model hPA).add_succ]
        exact (unchanged _ before).trans (rest j previous)
      · exact last

end OpenTuring.Arithmetic.Model
