/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.Arithmetic.BetaTraces

/-! Powers of two in a model of Peano arithmetic, defined by a coded doubling trace. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder

/-- Specification of `p = 2 ^ n` via a `β`-sequence of doubling steps. -/
def pow2Spec (A : Type) [L_arith.Structure A] (n p : A) : Prop :=
  ∃ a b : A,
    betaA A a b (zeroA A) = ofNatA A 1 ∧
    (∀ i : A, ltA A i n →
      betaA A a b (succA A i) = mulA A (ofNatA A 2) (betaA A a b i)) ∧
    betaA A a b n = p

section ClassicalPow2

open Classical in
/-- Binary exponential `2^n` inside any `L_arith`-structure (defined via `β`-sequences). -/
noncomputable def pow2A (A : Type) [L_arith.Structure A] (n : A) : A :=
  if h : ∃ p : A, pow2Spec A n p then Classical.choose h else zeroA A

end ClassicalPow2

section BetaPow2PA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
private theorem pa_definable2_pow2Spec : Definable2 A (pow2Spec A) := by
  have atZero := pa_definable_beta (n := 4) hPA (.proj 2) (.proj 3) (.const (zeroA A))
  have atEnd := pa_definable_beta (n := 4) hPA (.proj 2) (.proj 3) (.proj 0)
  have initial := atZero.eq (.const (ofNatA A 1))
  have final := atEnd.eq (.proj 1)
  have before : FiniteDefinable L_arith A (fun args : Fin 5 → A => ltA A (args 4) (args 0)) :=
    FiniteDefinable.app₂ definable_lt (.proj 4) (.proj 0)
  have entry := pa_definable_beta (n := 5) hPA (.proj 2) (.proj 3) (.proj 4)
  have next := pa_definable_beta (n := 5) hPA (.proj 2) (.proj 3)
    (FiniteDefinableFunction.comp definable_succ (.proj 4))
  have increments := before.imp (next.eq
    (FiniteDefinableFunction.app₂ definable_mul (.const (ofNatA A 2)) entry))
  have allIncrements :
      FiniteDefinable L_arith A (fun args : Fin 4 → A =>
        ∀ i, ltA A i (args 0) → betaA A (args 2) (args 3) (succA A i) =
          mulA A (ofNatA A 2) (betaA A (args 2) (args 3) i)) :=
    FiniteDefinable.all
      (R := fun args i => ltA A i (args 0) →
        betaA A (args 2) (args 3) (succA A i) = mulA A (ofNatA A 2) (betaA A (args 2) (args 3) i))
      increments
  apply FiniteDefinable.equiv _ ((initial.and (allIncrements.and final)).exists_tuple 2)
  intro args
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨![a, b], h⟩
  · rintro ⟨witness, h⟩
    exact ⟨witness 0, witness 1, h⟩

theorem pa_pow2_exists (n : A) : ∃ p : A, pow2Spec A n p := by
  have hP : Definable1 A (fun k => ∃ p : A, pow2Spec A k p) :=
    Definable1.ex (pa_definable2_pow2Spec hPA)
  refine pa_induction hPA (P := fun k => ∃ p, pow2Spec A k p) hP ?_ ?_ n
  · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (ofNatA A 1) with ⟨a, b, _, h0⟩
    exact ⟨ofNatA A 1, a, b, h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
  · rintro k ⟨p, a, b, h0, hstep, hk⟩
    let p' := mulA A (ofNatA A 2) p
    rcases pa_beta_extend hPA a b (succA A k) p' with ⟨a', b', hagree, hs⟩
    refine ⟨p', a', b', ?_, ?_, hs⟩
    · rw [hagree (zeroA A) ⟨k, pa_zero_add hPA _⟩, h0]
    · intro i hi
      rw [pa_lt_succ_iff_le hPA] at hi
      by_cases hik : i = k
      · subst hik
        have hi_lt : ltA A i (succA A i) := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
        rw [hs, hagree i hi_lt, hk]
      · have hilt : ltA A i k := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi, hik⟩
        have hi1 : ltA A i (succA A k) := pa_lt_of_lt_of_le hPA hilt
          ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
        have hsi : ltA A (succA A i) (succA A k) := by
          rcases hilt with ⟨d, hd⟩
          exact ⟨d, by rw [← hd, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]⟩
        rw [hagree (succA A i) hsi, hagree i hi1, hstep i hilt]

theorem pa_pow2_uniq {n p₁ p₂ : A} (h1 : pow2Spec A n p₁) (h2 : pow2Spec A n p₂) : p₁ = p₂ := by
  rcases h1 with ⟨a₁, b₁, h10, h1s, h1n⟩
  rcases h2 with ⟨a₂, b₂, h20, h2s, h2n⟩
  have hagree : ∀ k : A, leA A k n → betaA A a₁ b₁ k = betaA A a₂ b₂ k := by
    refine pa_induction hPA ?_ ?_ ?_
    · have h_b1 : DefinableFun1 A (betaA A a₁ b₁) := pa_definable_beta hPA (.const a₁) (.const b₁) (.proj 0)
      have h_b2 : DefinableFun1 A (betaA A a₂ b₂) := pa_definable_beta hPA (.const a₂) (.const b₂) (.proj 0)
      exact (Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const n)).imp
        (Definable1.eq_funs h_b1 h_b2)
    · intro _; exact h10.trans h20.symm
    · intro k ih hk_le
      have hk_lt : ltA A k n := by
        rcases hk_le with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
      have hk_le' : leA A k n :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]⟩ hk_le
      rw [h1s k hk_lt, h2s k hk_lt, ih hk_le']
  rw [← h1n, ← h2n]
  exact hagree n (pa_le_refl hPA n)

theorem pa_pow2Spec_pow2 (n : A) : pow2Spec A n (pow2A A n) := by
  have hex := pa_pow2_exists hPA n
  simpa only [pow2A, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_pow2_of_spec {n p : A} (h : pow2Spec A n p) : pow2A A n = p :=
  pa_pow2_uniq hPA (pa_pow2Spec_pow2 hPA n) h

theorem pa_pow2_zero : pow2A A (zeroA A) = ofNatA A 1 := by
  rcases pa_pow2Spec_pow2 hPA (zeroA A) with ⟨a, b, h0, _, hz⟩
  rw [← hz, h0]

theorem pa_pow2_succ (n : A) : pow2A A (succA A n) = mulA A (ofNatA A 2) (pow2A A n) := by
  rcases pa_pow2Spec_pow2 hPA (succA A n) with ⟨a, b, h0, hs, hsn⟩
  have hn_lt : ltA A n (succA A n) := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
  have hspec_n : pow2Spec A n (betaA A a b n) :=
    ⟨a, b, h0, fun i hi => hs i (pa_lt_of_lt_of_le hPA hi
      ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩), rfl⟩
  rw [← hsn, hs n hn_lt, pa_pow2_of_spec hPA hspec_n]

theorem pa_definableFun1_pow2 : DefinableFun1 A (pow2A A) := by
  exact Definable2.equiv (fun n p =>
    ⟨fun hp => hp ▸ pa_pow2Spec_pow2 hPA n, pa_pow2_of_spec hPA⟩) (pa_definable2_pow2Spec hPA)

theorem pa_pow2_pos (n : A) : ltA A (zeroA A) (pow2A A n) := by
  refine pa_induction hPA (P := fun n => ltA A (zeroA A) (pow2A A n)) ?_ ?_ ?_ n
  · exact Definable1.comp2 Definable2.lt (DefinableFun1.const (zeroA A)) (pa_definableFun1_pow2 hPA)
  · rw [pa_pow2_zero hPA]; exact ⟨zeroA A, by rw [pa_zero_add hPA]; rfl⟩
  · intro k hk
    rw [pa_pow2_succ hPA]
    rcases hk with ⟨w, hw⟩
    refine ⟨addA A w (succA A w), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [← hw, pa_zero_add hPA, h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA,
      pa_zero_add hPA,
      pa_zero_add hPA, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]

end BetaPow2PA

end OpenTuring.Arithmetic.Model
