/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.BetaTraces.Segments
public import OpenTuring.Arithmetic.Model.BinaryHistory.Reach
public import OpenTuring.Arithmetic.Model.Curried

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory

open OpenTuring.Arithmetic
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Machine.Binary.Terminal
section Determinism

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_ofNat_succ_ne_zero (n : ℕ) : ofNatA A (n + 1) ≠ zeroA A :=
  (basicLaws_of_model hPA).succ_ne_zero (ofNatA A n)

theorem arithStepA_det {N : ℕ} {M : TM N} {z z₁ z₂ : A}
    (h1 : ArithStepA A M z z₁) (h2 : ArithStepA A M z z₂) : z₁ = z₂ := by
  unfold ArithStepA at h1 h2
  rcases h1 with ⟨hq0, rfl⟩ | ⟨q1, b1, hq1, hb1, htr1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨q2, _, hq2, _, _⟩
    · rfl
    · exact absurd (hq2.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q2.val)
  · rcases h2 with ⟨hq0, _⟩ | ⟨q2, b2, hq2, hb2, htr2⟩
    · exact absurd (hq1.symm.trans hq0) (pa_ofNat_succ_ne_zero hPA q1.val)
    · have hqeq : q1 = q2 := by
        have hnat := pa_ofNat_inj hPA (hq1.symm.trans hq2)
        exact Fin.ext (by omega)
      have hbeq : b1 = b2 := by
        have hnat := pa_ofNat_inj hPA (hb1.symm.trans hb2)
        cases b1 <;> cases b2 <;> simp_all
      subst hqeq; subst hbeq
      cases hdir : (M.trans q1 b1).dir <;> simp only [hdir] at htr1 htr2 <;> exact htr1.trans
        htr2.symm

/-- Shifted agreement of two `ArithReachesA` traces starting from the same config at offset `i₀`. -/
theorem arithReachesA_shift_agree {N : ℕ} {M : TM N}
    {k a b z₀ zₖ m am bm z₁ i₀ : A}
    (h1 : ArithReachesA A M k a b z₀ zₖ)
    (h2 : ArithReachesA A M m am bm (betaA A a b i₀) z₁) :
    ∀ j : A, leA A (addA A i₀ j) k → leA A j m →
      betaA A a b (addA A i₀ j) = betaA A am bm j := by
  exact BetaTraces.shift_agree (R := ArithStepA A M) hPA (arithStepA_det hPA) h1 rfl h2

/-- Once an `ArithReachesA` trace reaches a halted config (`cFstA = 0`), it stays constant. -/
theorem arithReachesA_halted_const {N : ℕ} {M : TM N}
    {m a b z₀ z₁ t : A}
    (hr : ArithReachesA A M m a b z₀ z₁)
    (hh : cFstA A (betaA A a b t) = zeroA A) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t := by
  exact BetaTraces.fixed_suffix (R := ArithStepA A M) hPA (arithStepA_det hPA)
    hr rfl (Or.inl ⟨hh, rfl⟩)

/-- **Core TM Budget-Advancement Lemma**: given a halting trace `(k, a, b)` ending at `z_halt`
(`cFstA z_halt = 0`), any `ArithReach` from `beta a b i₀` to a non-halted config `z₁`
(`cFstA z₁ ≠ 0`) lands strictly within `k` at some `i₁ = i₀ + m ≤ k`; and if `z₁ ≠ beta a b i₀`,
the remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_nonhalted {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReach A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A m d₁ = d₀ ∧ addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ (betaA A a b i₀ ≠ z₁ → ltA A d₁ d₀) := by
  obtain ⟨m, am, bm, other⟩ := hreach
  have live : z₁ ≠ z_halt := fun e => hz1_live (e.symm ▸ hq_halt)
  obtain ⟨d, sum, fits, hit, strict⟩ := BetaTraces.advance (R := ArithStepA A M) hPA
    (arithStepA_det hPA) hhalt_tr (Or.inl ⟨hq_halt, rfl⟩) hid rfl other live
  refine ⟨m, d, sum, fits, hit, fun ne => strict (fun eq => ne ?_)⟩
  rwa [eq, (basicLaws_of_model hPA).add_zero] at hit

/-- Strictly positive-step reachability (`≥ 1` `ArithStepA` step) inside `A ⊨ PA`. -/
def ArithReachPos {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ z₁ : A) : Prop :=
  ∃ z_mid : A, ArithStepA A M z₀ z_mid ∧ ArithReach A M z_mid z₁

theorem arithReachPos_trans_right {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReachPos A M z₀ z₁) (h2 : ArithReach A M z₁ z₂) :
    ArithReachPos A M z₀ z₂ := by
  rcases h1 with ⟨zm, hst, hr⟩
  exact ⟨zm, hst, arithReach_trans hPA hr h2⟩

theorem arithReachPos_of_ne {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hr : ArithReach A M z₀ z₁) (hne : z₀ ≠ z₁) : ArithReachPos A M z₀ z₁ := by
  obtain ⟨m, am, bm, trace⟩ := hr
  rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
  · exact absurd (trace.1.symm.trans trace.2.2) hne
  · obtain ⟨mid, c, d, edge, tail⟩ := BetaTraces.uncons hPA trace
    exact ⟨mid, edge, m', c, d, tail⟩

/-- Strictly positive-step TM budget advancement: if `ArithReachPos A M (beta a b i₀) z₁`
with `cFstA z₁ ≠ 0`, then remaining distance strictly decreases (`d₁ < d₀`). -/
theorem arithReachesA_advance_pos {N : ℕ} {M : TM N}
    {k a b z₀ z_halt i₀ d₀ z₁ : A}
    (hhalt_tr : ArithReachesA A M k a b z₀ z_halt)
    (hq_halt : cFstA A z_halt = zeroA A)
    (hid : addA A i₀ d₀ = k)
    (hreach : ArithReachPos A M (betaA A a b i₀) z₁)
    (hz1_live : cFstA A z₁ ≠ zeroA A) :
    ∃ m d₁ : A, addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = z₁ ∧ ltA A d₁ d₀ := by
  obtain ⟨mid, step, m, a', b', rest⟩ := hreach
  obtain ⟨c, d, first⟩ := BetaTraces.single hPA step
  obtain ⟨u, v, other⟩ := BetaTraces.trans hPA first rest
  have live : z₁ ≠ z_halt := fun e => hz1_live (e.symm ▸ hq_halt)
  obtain ⟨left, _, fits, hit, strict⟩ := BetaTraces.advance (R := ArithStepA A M) hPA
    (arithStepA_det hPA) hhalt_tr (Or.inl ⟨hq_halt, rfl⟩) hid rfl other live
  refine ⟨_, left, fits, hit, strict ?_⟩
  rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA]
  exact (basicLaws_of_model hPA).succ_ne_zero _

/-- Backward `ArithHaltsFrom` along any `ArithReach` to a non-halted configuration. -/
theorem arithHaltsFrom_of_reach_bwd {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hreach : ArithReach A M z₀ z₁) (hz1_live : cFstA A z₁ ≠ zeroA A)
    (hh : ArithHaltsFrom A M z₀) :
    ArithHaltsFrom A M z₁ := by
  rcases hh with ⟨z_halt, ⟨k, a, b, htr⟩, hq_halt⟩
  have hreach' : ArithReach A M (betaA A a b (zeroA A)) z₁ := by rwa [htr.1]
  rcases arithReachesA_advance_nonhalted hPA htr hq_halt (pa_zero_add hPA k) hreach' hz1_live with
    ⟨m, d, _, hmd_k, hbm, _⟩
  rw [pa_zero_add hPA] at hmd_k hbm
  obtain ⟨c, e, tail⟩ := BetaTraces.suffix hPA htr hmd_k
  rw [hbm] at tail
  exact ⟨z_halt, ⟨d, c, e, tail⟩, hq_halt⟩

end Determinism

end OpenTuring.Arithmetic.Model.BinaryHistory
