/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.BinaryHistory.Reach
public import OpenTuring.Arithmetic.Model.Curried

@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory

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
  have hdef : Definable1 A (fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) := by
    have hadd := DefinableFun1.add_left i₀
    have hle1 : Definable1 A (fun j => leA A (addA A i₀ j) k) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const k)
    have hle2 : Definable1 A (fun j => leA A j m) :=
      Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)
    have heq : Definable1 A (fun j => betaA A a b (addA A i₀ j) = betaA A am bm j) :=
      Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp hadd)
        (DefinableFun1.beta hPA am bm)
    exact hle1.imp (hle2.imp heq)
  refine pa_induction hPA (P := fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) hdef ?_ ?_
  · intro _ _
    rw [(basicLaws_of_model hPA).add_zero, h2.1]
  · intro j ih hle_k hle_m
    have hlt1 : ltA A (addA A i₀ j) k := by
      rcases hle_k with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, pa_succ_add hPA]⟩
    have hlt2 : ltA A j m := by
      rcases hle_m with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
    have hle1' : leA A (addA A i₀ j) k := ((pa_lt_iff_le_and_ne hPA).mp hlt1).1
    have hle2' : leA A j m := ((pa_lt_iff_le_and_ne hPA).mp hlt2).1
    have hcur := ih hle1' hle2'
    have hs1 := h1.2.1 (addA A i₀ j) hlt1
    have hs2 := h2.2.1 j hlt2
    rw [← hcur] at hs2
    rw [(basicLaws_of_model hPA).add_succ]
    exact arithStepA_det hPA hs1 hs2

/-- Once an `ArithReachesA` trace reaches a halted config (`cFstA = 0`), it stays constant. -/
theorem arithReachesA_halted_const {N : ℕ} {M : TM N}
    {m a b z₀ z₁ t : A}
    (hr : ArithReachesA A M m a b z₀ z₁)
    (hh : cFstA A (betaA A a b t) = zeroA A) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t := by
  have hdef : Definable1 A (fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t) := by
    have hadd := DefinableFun1.add_left t
    have hle : Definable1 A (fun d => leA A (addA A t d) m) :=
      Definable1.comp2 Definable2.le hadd (DefinableFun1.const m)
    have heq : Definable1 A (fun d => betaA A a b (addA A t d) = betaA A a b t) :=
      Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp hadd)
        (DefinableFun1.const (betaA A a b t))
    exact hle.imp heq
  refine pa_induction hPA (P := fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = betaA A a b t) hdef ?_ ?_
  · intro _; rw [(basicLaws_of_model hPA).add_zero]
  · intro d ih hle
    have hlt : ltA A (addA A t d) m := by
      rcases hle with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, pa_succ_add hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hstep := hr.2.1 (addA A t d) hlt
    rw [hcur] at hstep
    have hstay : ArithStepA A M (betaA A a b t) (betaA A a b t) := Or.inl ⟨hh, rfl⟩
    rw [(basicLaws_of_model hPA).add_succ]
    exact arithStepA_det hPA hstep hstay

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
  rcases hreach with ⟨m, am, bm, hr_m⟩
  rcases pa_le_total hPA m d₀ with ⟨d₁, hmd⟩ | ⟨r, hdr⟩
  · have him_le_k : leA A (addA A i₀ m) k :=
      ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid]⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m m him_le_k (pa_le_refl hPA m)
    rw [hr_m.2.2] at hag
    refine ⟨m, d₁, hmd, by rw [pa_add_assoc hPA, hmd, hid], hag, fun hne => ?_⟩
    have hm_ne : m ≠ zeroA A := by
      intro hm0
      rw [hm0, (basicLaws_of_model hPA).add_zero] at hag
      exact hne hag
    rcases pa_cases hPA m with hm0 | ⟨m', rfl⟩
    · exact absurd hm0 hm_ne
    · refine ⟨m', ?_⟩
      rw [(basicLaws_of_model hPA).add_succ, pa_add_comm hPA d₁ m', ← pa_succ_add hPA, hmd]
  -- Contradiction: `d₀ ≤ m` implies `hr_m` hits `z_halt` at step `d₀` and stutters to `z₁ = z_halt`
  · have hd0_le_m : leA A d₀ m := ⟨r, hdr⟩
    have hag := arithReachesA_shift_agree hPA hhalt_tr hr_m d₀
      (by rw [hid]; exact pa_le_refl hPA k) hd0_le_m
    rw [hid, hhalt_tr.2.2] at hag
    have hq_d0 : cFstA A (betaA A am bm d₀) = zeroA A := by rw [← hag]; exact hq_halt
    have hconst := arithReachesA_halted_const hPA hr_m hq_d0 r
      (by rw [hdr]; exact pa_le_refl hPA m)
    rw [hdr, hr_m.2.2] at hconst
    exact absurd (by rw [hconst, hq_d0]) hz1_live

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
  rcases hr with ⟨m, am, bm, h0, hsteps, hm⟩
  rcases pa_cases hPA m with rfl | ⟨m', rfl⟩
  · exact absurd (h0.symm.trans hm) hne
  · have h0lt : ltA A (zeroA A) (succA A m') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m')
    have hst0 : ArithStepA A M z₀ (betaA A am bm (succA A (zeroA A))) := by
      rw [← h0]; exact hsteps (zeroA A) h0lt
    -- Shift `(am, bm)` left by 1 to witness `ArithReach A M (beta am bm 1) z₁`
    have hP : Definable1 A (fun t => ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j)) := by
      let ft : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
      have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
        have heq : (fun u j => betaA A (fa u) (fb u) j) =
            fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
          funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
        rw [heq]
        exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
              (DefinableFun2.comp_left hfb)))
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A am bm (succA A j)) :=
        (DefinableFun1.beta hPA am bm).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (p := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hft)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ t : A, ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j) := by
      refine pa_induction hPA (P := fun t => ∃ a' b' : A,
        ∀ j : A, leA A j t → betaA A a' b' j = betaA A am bm (succA A j)) hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A am bm (succA A
          (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro t ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A t) (betaA A am bm (succA A (succA A t))) with
          ⟨a'', b'', hag, hst⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
        · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
        · exact hst
    rcases hshift m' with ⟨a', b', ha'⟩
    refine ⟨betaA A am bm (succA A (zeroA A)), hst0, m', a', b',
      ha' (zeroA A) (pa_zero_le hPA m'), fun j hj => ?_, (ha' m' (pa_le_refl hPA m')).trans hm⟩
    have hj_le : leA A j m' := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) m' := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le]
    exact hsteps (succA A j) ((pa_lt_succ_iff_le hPA).mpr hsj_le)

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
  rcases hreach with ⟨z_mid, hstep0, hrest⟩
  -- `d₀` must be `succ d₀'`, because if `d₀ = 0` then `beta i₀ = z_halt` so `z_mid = z_halt` and
  -- `z₁ = z_halt`
  rcases pa_cases hPA d₀ with rfl | ⟨d₀', rfl⟩
  · have hi_k : i₀ = k := by simpa [(basicLaws_of_model hPA).add_zero] using hid
    have hq_i0 : cFstA A (betaA A a b i₀) = zeroA A := by rw [hi_k, hhalt_tr.2.2]; exact hq_halt
    have hmid_eq : z_mid = betaA A a b i₀ := arithStepA_det hPA hstep0 (Or.inl ⟨hq_i0, rfl⟩)
    rcases hrest with ⟨m, am, bm, hr⟩
    have hq_0 : cFstA A (betaA A am bm (zeroA A)) = zeroA A := by rw [hr.1, hmid_eq]; exact hq_i0
    have hconst :=
      arithReachesA_halted_const hPA hr hq_0 m (by rw [pa_zero_add hPA]; exact pa_le_refl hPA m)
    rw [pa_zero_add hPA, hr.2.2] at hconst
    exact absurd (by rw [hconst, hq_0]) hz1_live
  · have hilt : ltA A i₀ k := ⟨d₀', by simpa [(basicLaws_of_model hPA).add_succ] using hid⟩
    have hmid_eq : z_mid = betaA A a b (succA A i₀) :=
      arithStepA_det hPA hstep0 (hhalt_tr.2.1 i₀ hilt)
    rw [hmid_eq] at hrest
    have hid' : addA A (succA A i₀) d₀' = k := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hid
    rcases arithReachesA_advance_nonhalted hPA hhalt_tr hq_halt hid' hrest hz1_live with
      ⟨m, d₁, hmd, hid1, hbm, _⟩
    refine ⟨succA A m, d₁, ?_, ?_, ?_⟩
    · rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]; exact hid1
    · rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]; exact hbm
    · exact ⟨m, by rw [(basicLaws_of_model hPA).add_succ, pa_add_comm hPA d₁ m, hmd]⟩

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
  -- Extract the suffix `[m .. m+d]` of `beta a b` via `pa_induction`
  have hP : Definable1 A (fun t => ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j)) := by
    let ft : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) j) := by
      have heq : (fun u j => betaA A (fa u) (fb u) j) =
          fun u j => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A j) (fb u))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (addA A m j)) :=
      (DefinableFun1.beta hPA a b).comp (DefinableFun1.add_left m)
    exact Definable1.ex_pair hPA
      (p := fun t a' b' => ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j))
      (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
        (DefinableFun2.comp_left hft)).imp
        (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
  have hshift : ∀ t : A, ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j) := by
    refine pa_induction hPA (P := fun t => ∃ a' b' : A,
      ∀ j : A, leA A j t → betaA A a' b' j = betaA A a b (addA A m j)) hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
        (addA A m (zeroA A))) with
        ⟨a0, b0, _, h0'⟩
      exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
    · rintro t ⟨a', b', ha'⟩
      rcases pa_beta_extend hPA a' b' (succA A t) (betaA A a b (addA A m (succA A t))) with
        ⟨a'', b'', hag, hst⟩
      refine ⟨a'', b'', fun j hj => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjt | rfl
      · exact (hag j ((pa_lt_succ_iff_le hPA).mpr hjt)).trans (ha' j hjt)
      · exact hst
  rcases hshift d with ⟨a', b', ha'⟩
  refine ⟨z_halt, ⟨d, a', b', ?_, ?_, ?_⟩, hq_halt⟩
  · rw [ha' (zeroA A) (pa_zero_le hPA d), (basicLaws_of_model hPA).add_zero, hbm]
  · intro j hj
    have hj_le : leA A j d := ((pa_lt_iff_le_and_ne hPA).mp hj).1
    have hsj_le : leA A (succA A j) d := by
      rcases hj with ⟨r, hr⟩; exact ⟨r, by rw [← hr, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
    have hmj_lt : ltA A (addA A m j) k := by
      rcases hj with ⟨r, hr⟩
      exact ⟨r, by rw [← hmd_k, ← hr, pa_add_assoc hPA]⟩
    rw [ha' j hj_le, ha' (succA A j) hsj_le, (basicLaws_of_model hPA).add_succ]
    exact htr.2.1 (addA A m j) hmj_lt
  · rw [ha' d (pa_le_refl hPA d), hmd_k, htr.2.2]

end Determinism

end OpenTuring.Arithmetic.Model.BinaryHistory
