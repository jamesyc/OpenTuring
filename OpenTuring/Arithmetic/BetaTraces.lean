/-
The concatenation argument is generalized from Cryptids CProofArith.
Copyright (c) 2026 Google LLC. Released under Apache 2.0.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Sequences
@[expose] public section

namespace OpenTuring.Arithmetic.BetaTraces
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A]

/-- A bounded arithmetic trace for any relation on coded states. -/
noncomputable def Trace (R : A → A → Prop) (n a b first last : A) : Prop :=
  betaA A a b (zeroA A) = first ∧
  (∀ i, ltA A i n → R (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b n = last

variable (hPA : A ⊨ PA) {R : A → A → Prop}
include hPA

theorem refl (x : A) : ∃ a b, Trace R (zeroA A) a b x x := by
  obtain ⟨a, b, _, first⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) x
  exact ⟨a, b, first, fun i hi => (pa_not_lt_zero hPA i hi).elim, first⟩

theorem single {x y : A} (edge : R x y) : ∃ a b, Trace R (ofNatA A 1) a b x y := by
  obtain ⟨a₀, b₀, _, first⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) x
  obtain ⟨a, b, agrees, last⟩ := pa_beta_extend hPA a₀ b₀ (ofNatA A 1) y
  have lt01 : ltA A (zeroA A) (ofNatA A 1) :=
    (pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 1)
  refine ⟨a, b, (agrees _ lt01).trans first, ?_, last⟩
  intro i hi
  obtain ⟨k, hk, rfl⟩ := pa_lt_ofNat_cases hPA hi
  have zero : k = 0 := by omega
  subst k
  simpa only [pa_ofNat_zero, agrees _ lt01, first,
    show succA A (zeroA A) = ofNatA A 1 from rfl, last] using edge

theorem trans {k₁ a₁ b₁ k₂ a₂ b₂ : A} {st₀ st₁ st₂ : A}
    (h1 : Trace R k₁ a₁ b₁ st₀ st₁)
    (h2 : Trace R k₂ a₂ b₂ st₁ st₂) :
    ∃ a b : A, Trace R (addA A k₁ k₂) a b st₀ st₂ := by
  obtain ⟨a, b, ha1, ha2⟩ := pa_beta_splice hPA k₁ a₁ b₁ k₂ a₂ b₂ k₁
    (pa_le_refl hPA k₁) (fun _ => h1.2.2.trans h2.1.symm)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [ha1 (zeroA A) (pa_zero_le hPA k₁), h1.1]
  · intro i hi
    rcases pa_le_total hPA k₁ i with hk1_le_i | hi_le_k1
    · rcases hk1_le_i with ⟨j, rfl⟩
      have hj_lt_k2 : ltA A j k₂ := by
        rcases hi with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [pa_add_assoc hPA] at hd
        exact pa_add_left_cancel hPA hd
      have hj_le_k2 : leA A j k₂ := ((pa_lt_iff_le_and_ne hPA).mp hj_lt_k2).1
      have hsj_le_k2 : leA A (succA A j) k₂ := by
        rcases hj_lt_k2 with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
      rw [ha2 j hj_le_k2, ← (basicLaws_of_model hPA).add_succ k₁ j, ha2 (succA A j) hsj_le_k2]
      exact h2.2.1 j hj_lt_k2
    · by_cases hik : i = k₁
      · subst hik
        have hk2_pos : ltA A (zeroA A) k₂ := by
          rcases hi with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          rw [pa_zero_add hPA]
          exact pa_add_left_cancel hPA hd
        have h1_le_k2 : leA A (ofNatA A 1) k₂ := by
          rcases hk2_pos with ⟨d₀, hd₀⟩
          refine ⟨d₀, ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, ← hd₀,
            pa_zero_add hPA]
        have hzero_le : leA A (zeroA A) k₂ := pa_zero_le hPA k₂
        have hleft : betaA A a b i = betaA A a₂ b₂ (zeroA A) := by
          conv_lhs => rw [← (basicLaws_of_model hPA).add_zero i]
          exact ha2 (zeroA A) hzero_le
        have hright : betaA A a b (succA A i) = betaA A a₂ b₂ (succA A (zeroA A)) := by
          conv_lhs => rw [← (basicLaws_of_model hPA).add_zero i, ← (basicLaws_of_model hPA).add_succ i (zeroA A)]
          exact ha2 (succA A (zeroA A)) h1_le_k2
        rw [hleft, hright]
        exact h2.2.1 (zeroA A) hk2_pos
      · have hi_lt : ltA A i k₁ := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_le_k1, hik⟩
        have hsi_le : leA A (succA A i) k₁ := by
          rcases hi_lt with ⟨d, hd⟩
          exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
        rw [ha1 i hi_le_k1, ha1 (succA A i) hsi_le]
        exact h1.2.1 i hi_lt
  · rw [ha2 k₂ (pa_le_refl hPA k₂), h2.2.2]


end OpenTuring.Arithmetic.BetaTraces
