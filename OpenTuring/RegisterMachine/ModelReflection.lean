/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.RegisterMachine.ModelTransfer

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelTransfer

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine.ModelDefinability OpenTuring.RegisterMachine.ModelReachability
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem arithRMStep_det {R P : ℕ} {prog : Program (Fin R) (Fin P)} {s s₁ s₂ : ArithRMState A R P}
    (h1 : ArithRMStep A prog s s₁) (h2 : ArithRMStep A prog s s₂) : s₁ = s₂ := by
  unfold ArithRMStep at h1 h2
  cases hpi : prog s.pc with
  | halt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | jmp tgt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | inc k nxt => simp only [hpi] at h1 h2; exact h1.trans h2.symm
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h1 h2
    rcases h1 with ⟨hz1, rfl⟩ | ⟨r1, hs1, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨r2, hs2, _⟩
      · rfl
      · exact absurd (hs2.symm.trans hz1) ((basicLaws_of_model hPA).succ_ne_zero r2)
    · rcases h2 with ⟨hz2, _⟩ | ⟨r2, hs2, rfl⟩
      · exact absurd (hs1.symm.trans hz2) ((basicLaws_of_model hPA).succ_ne_zero r1)
      · have hr : r1 = r2 := (basicLaws_of_model hPA).succ_inj (hs1.symm.trans hs2)
        subst hr; rfl

theorem arithRMStepCode_det {R P : ℕ} {prog : Program (Fin R) (Fin P)} {u v₁ v₂ : A}
    (h1 : ArithRMStepCode A prog u v₁) (h2 : ArithRMStepCode A prog u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨s1, s1', hu1, rfl, hst1⟩
  rcases h2 with ⟨s2, s2', hu2, rfl, hst2⟩
  have hs : s1 = s2 := pa_encodeRMState_inj hPA (hu1.symm.trans hu2)
  subst hs
  exact congrArg (encodeRMStateA A) (arithRMStep_det hPA hst1 hst2)

/-- A halting trace of standard length reflects to a native run. Only
the time coordinate has to be standard, even if the β-code is not. -/
theorem halts_of_standard_trace {R P : Nat} {prog : Program (Fin R) (Fin P)}
    {start : State (Fin R) (Fin P)} {finish : ArithRMState A R P}
    {k : Nat} {a b : A}
    (tr : ArithRMReaches A prog (ofNatA A k) a b (ArithRMState.ofNat A start) finish)
    (stop : prog finish.pc = .halt) : PartialRun.Halts (step prog) start := by
  by_contra never
  have live (i : Nat) (hi : i ≤ k) :
      ∃ s, PartialRun.advance (step prog) start i = some s ∧
        betaA A a b (ofNatA A i) = encodeRMStateA A (ArithRMState.ofNat A s) := by
    induction i with
    | zero => exact ⟨start, rfl, tr.1⟩
    | succ i ih =>
      obtain ⟨s, run, atS⟩ := ih (by omega)
      cases e : step prog s with
      | none => exact (never ⟨i, s, run, e⟩).elim
      | some t =>
        refine ⟨t, by rw [PartialRun.advance_succ, run]; exact e, ?_⟩
        exact arithRMStepCode_det hPA (tr.2.1 _ ((pa_ofNat_lt_iff hPA).mpr hi))
          ⟨_, _, atS, rfl, rmStep_arithRMStep prog e⟩
  obtain ⟨s, run, atS⟩ := live k le_rfl
  have eq := pa_encodeRMState_inj hPA (atS.symm.trans tr.2.2)
  have halt : prog s.pc = .halt := (congrArg (fun t => prog t.pc) eq).trans stop
  exact never ⟨k, s, run, by simp [step, halt]⟩

/-- Shifted agreement of two `ArithRMReaches` traces starting from the same state at offset `i₀`. -/
theorem arithRMReaches_shift_agree {R P : ℕ} {prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)}
    {k a b m am bm i₀ : A} {s₀ sₖ s₁ s_mid : ArithRMState A R P}
    (h1 : ArithRMReaches A prog k a b s₀ sₖ)
    (hmid : betaA A a b i₀ = encodeRMStateA A s_mid)
    (h2 : ArithRMReaches A prog m am bm s_mid s₁) :
    ∀ j : A, leA A (addA A i₀ j) k → leA A j m →
      betaA A a b (addA A i₀ j) = betaA A am bm j := by
  have hdef : Definable1 A (fun j =>
      leA A (addA A i₀ j) k → leA A j m → betaA A a b (addA A i₀ j) = betaA A am bm j) := by
    have hadd := DefinableFun1.add_left i₀
    exact (Definable1.comp2 Definable2.le hadd (DefinableFun1.const k)).imp
      ((Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)).imp
        (Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp hadd)
          (DefinableFun1.beta hPA am bm)))
  refine Definable1.induction hPA hdef ?_ ?_
  · intro _ _; rw [(basicLaws_of_model hPA).add_zero, hmid, h2.1]
  · intro j ih hle_k hle_m
    have hlt1 : ltA A (addA A i₀ j) k := by
      rcases hle_k with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, pa_succ_add hPA]⟩
    have hlt2 : ltA A j m := by
      rcases hle_m with ⟨d, hd⟩
      exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt1).1 ((pa_lt_iff_le_and_ne hPA).mp hlt2).1
    have hs1 := h1.2.1 (addA A i₀ j) hlt1
    have hs2 := h2.2.1 j hlt2
    rw [← hcur] at hs2
    rw [(basicLaws_of_model hPA).add_succ]
    exact arithRMStepCode_det hPA hs1 hs2

/-- Once an `ArithRMReaches` trace hits a `.halt` state `s_h`, it stays constant at `s_h`. -/
theorem arithRMReaches_halted_const {R P : ℕ} {prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)}
    {m a b t : A} {s₀ s₁ s_h : ArithRMState A R P}
    (hr : ArithRMReaches A prog m a b s₀ s₁)
    (ht : betaA A a b t = encodeRMStateA A s_h)
    (hh : prog s_h.pc = .halt) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = encodeRMStateA A s_h := by
  have hdef : Definable1 A (fun d =>
      leA A (addA A t d) m → betaA A a b (addA A t d) = encodeRMStateA A s_h) := by
    have hadd := DefinableFun1.add_left t
    exact (Definable1.comp2 Definable2.le hadd (DefinableFun1.const m)).imp
      (Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp hadd)
        (DefinableFun1.const (encodeRMStateA A s_h)))
  refine Definable1.induction hPA hdef ?_ ?_
  · intro _; rw [(basicLaws_of_model hPA).add_zero, ht]
  · intro d ih hle
    have hlt : ltA A (addA A t d) m := by
      rcases hle with ⟨w, hw⟩
      exact ⟨w, by rw [← hw, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_succ, pa_succ_add hPA]⟩
    have hcur := ih ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hstep := hr.2.1 (addA A t d) hlt
    rw [hcur] at hstep
    have hstay : ArithRMStepCode A prog (encodeRMStateA A s_h) (encodeRMStateA A s_h) :=
      ⟨s_h, s_h, rfl, rfl, by unfold ArithRMStep; rw [hh]⟩
    rw [(basicLaws_of_model hPA).add_succ]
    exact arithRMStepCode_det hPA hstep hstay

/-- **Core RM Budget-Advancement Lemma**: given a halting RM trace `(k, a, b)` ending at `s_halt`,
any `ArithRMReaches` from `s` (at index `i₀` with `i₀ + d₀ = k`) to a distinct non-halted state `s'`
strictly decreases the remaining RM step budget (`d₁ < d₀`). -/
theorem arithRMReaches_advance_nonhalted {R P : ℕ} {prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)}
    {k a b i₀ d₀ m am bm : A} {s₀ s_halt s s' : ArithRMState A R P}
    (hhalt_tr : ArithRMReaches A prog k a b s₀ s_halt)
    (hhalt : prog s_halt.pc = .halt)
    (hid : addA A i₀ d₀ = k)
    (hcur : betaA A a b i₀ = encodeRMStateA A s)
    (hreach : ArithRMReaches A prog m am bm s s')
    (hs'_live : prog s'.pc ≠ .halt)
    (hne : s ≠ s') :
    ∃ d₁ : A, addA A (addA A i₀ m) d₁ = k ∧
      betaA A a b (addA A i₀ m) = encodeRMStateA A s' ∧ ltA A d₁ d₀ := by
  rcases pa_le_total hPA m d₀ with ⟨d₁, hmd⟩ | ⟨r, hdr⟩
  · have him_le_k : leA A (addA A i₀ m) k :=
      ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid]⟩
    have hag := arithRMReaches_shift_agree hPA hhalt_tr hcur hreach m him_le_k (pa_le_refl hPA m)
    rw [hreach.2.2] at hag
    have hm_ne : m ≠ zeroA A := by
      intro hm0
      rw [hm0, (basicLaws_of_model hPA).add_zero, hcur] at hag
      exact hne (pa_encodeRMState_inj hPA hag)
    rcases pa_cases hPA m with hm0 | ⟨m', rfl⟩
    · exact absurd hm0 hm_ne
    · refine ⟨d₁, by rw [pa_add_assoc hPA, hmd, hid], hag, ⟨m', ?_⟩⟩
      rw [(basicLaws_of_model hPA).add_succ, pa_add_comm hPA d₁ m', ← pa_succ_add hPA, hmd]
  · have hd0_le_m : leA A d₀ m := ⟨r, hdr⟩
    have hag := arithRMReaches_shift_agree hPA hhalt_tr hcur hreach d₀
      (by rw [hid]; exact pa_le_refl hPA k) hd0_le_m
    rw [hid, hhalt_tr.2.2] at hag
    have hconst := arithRMReaches_halted_const hPA hreach hag.symm hhalt r
      (by rw [hdr]; exact pa_le_refl hPA m)
    rw [hdr, hreach.2.2] at hconst
    have hseq := pa_encodeRMState_inj hPA hconst
    rw [hseq] at hs'_live
    exact absurd hhalt hs'_live

theorem arithRMHalts_of_step_bwd {R P : ℕ} (prog : Program (Fin R) (Fin P))
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog s₁ := by
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hp⟩
  rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
  · have hsk : s₀ = sₖ := pa_encodeRMState_inj hPA (h0.symm.trans hk)
    rw [← hsk] at hp
    have hs1 : s₁ = s₀ := by unfold ArithRMStep at hs; rw [hp] at hs; exact hs
    subst hs1
    exact arithRMHalts_refl hPA prog s₁ hp
  · -- Shift the `β`-sequence left by 1 via `pa_induction`
    have h0_lt : ltA A (zeroA A) (succA A k') :=
      (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA k')
    have hstep0 := hsteps (zeroA A) h0_lt
    rw [h0] at hstep0
    have hb1 : betaA A a b (succA A (zeroA A)) = encodeRMStateA A s₁ :=
      arithRMStepCode_det hPA hstep0 ⟨s₀, s₁, rfl, rfl, hs⟩
    have hP : Definable1 A (fun m => ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j)) := by
      let fm : A → A := cFstA A
      let fa : A → A := fun u => cFstA A (cSndA A u)
      let fb : A → A := fun u => cSndA A (cSndA A u)
      have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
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
      have hbeta_rhs : DefinableFun1 A (fun j => betaA A a b (succA A j)) :=
        (DefinableFun1.beta hPA a b).comp DefinableFun1.succ
      exact Definable1.ex_pair hPA
        (p := fun m a' b' => ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j))
        (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u (DefinableFun2.comp_right hbeta_rhs))))
    have hshift : ∀ m : A, ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j) := by
      refine pa_induction hPA (P := fun m => ∃ a' b' : A,
        ∀ j : A, leA A j m → betaA A a' b' j = betaA A a b (succA A j)) hP ?_ ?_
      · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b
          (succA A (zeroA A))) with
          ⟨a0, b0, _, h0'⟩
        exact ⟨a0, b0, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), h0']⟩
      · rintro m ⟨a', b', ha'⟩
        rcases pa_beta_extend hPA a' b' (succA A m) (betaA A a b (succA A (succA A m))) with
          ⟨a'', b'', hagree, hsm⟩
        refine ⟨a'', b'', fun j hj => ?_⟩
        rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · exact (hagree j ((pa_lt_succ_iff_le hPA).mpr hjm)).trans (ha' j hjm)
        · exact hsm
    rcases hshift k' with ⟨a', b', ha'⟩
    refine ⟨k', a', b', sₖ, ⟨(ha' (zeroA A) (pa_zero_le hPA k')).trans hb1, fun i hi => ?_,
      (ha' k' (pa_le_refl hPA k')).trans hk⟩, hp⟩
    have hsi_le : leA A (succA A i) k' := by
      rcases hi with ⟨d, hd⟩; exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
    have hi_le : leA A i k' := ((pa_lt_iff_le_and_ne hPA).mp hi).1
    have hsi_lt : ltA A (succA A i) (succA A k') := (pa_lt_succ_iff_le hPA).mpr hsi_le
    rw [ha' i hi_le, ha' (succA A i) hsi_le]
    exact hsteps (succA A i) hsi_lt

private theorem arithRMHalts_of_rmSteps_bwd {R P : ℕ} {prog : Program (Fin R) (Fin P)} :
    ∀ {k : ℕ} {s₁ s₂ : State (Fin R) (Fin P)},
      OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step prog) s₁ k = some s₂ →
      ArithRMHalts A prog (ArithRMState.ofNat A s₁) →
      ArithRMHalts A prog (ArithRMState.ofNat A s₂)
  | 0, _, _, h, hh => by
    simp only [OpenTuring.PartialRun.advance_zero, Option.some.injEq] at h; subst h; exact hh
  | k + 1, s₁, s₂, h, hh => by
    rw [OpenTuring.PartialRun.advance_succ_left] at h
    cases hs : OpenTuring.RegisterMachine.step prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      exact arithRMHalts_of_rmSteps_bwd h
        (arithRMHalts_of_step_bwd hPA prog (rmStep_arithRMStep prog hs) hh)

theorem arithRMHalts_of_rmStepsEq_bwd {R P : ℕ} {prog : Program (Fin R) (Fin P)} {k : ℕ} {s₁ s₂ : State (Fin R) (Fin P)}
    (h : OpenTuring.PartialRun.advance (OpenTuring.RegisterMachine.step prog) s₁ k = some s₂)
    (hh : ArithRMHalts A prog (ArithRMState.ofNat A s₁)) :
    ArithRMHalts A prog (ArithRMState.ofNat A s₂) := by
  exact arithRMHalts_of_rmSteps_bwd hPA h hh

/-- Backward bypass theorem: if the inlined program `prog'` halts from `s₀`, so does `prog`. -/
theorem arithRMHalts_bypass_bwd {R P : ℕ} (prog prog' : Program (Fin R) (Fin P))
    (hb : Bypasses prog prog') (s₀ : ArithRMState A R P)
    (hh : ArithRMHalts A prog' s₀) :
    ArithRMHalts A prog s₀ := by
  have hb' (pc : Fin P) : prog' pc = prog pc ∨ ∃ i, prog pc = .jmp i ∧ prog' pc = prog i :=
    (hb pc).imp id fun ⟨i, jump, same, _⟩ => ⟨i, jump, same⟩
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let P_bp : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cSndA A w →
      ArithRMHaltsCode A prog (cSndA A w)
  have hP_def : Definable1 A P_bp := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) :=
      (DefinableFun1.beta hPA a b).comp fi
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cSndA A w) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCode A prog (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA prog) fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_bp d := by
    refine pa_induction hPA (P := P_bp) hP_def ?_ ?_
    · intro w hi hbw
      have hik : cFstA A w = k := by simpa [(basicLaws_of_model hPA).add_zero] using hi
      rw [hik, hk] at hbw
      rw [← hbw]
      rcases hb' sₖ.pc with hEq | ⟨j, hjmp, hbp⟩
      · exact ⟨sₖ, rfl, arithRMHalts_refl hPA prog sₖ (hEq.symm.trans hhalt)⟩
      · have hsj : ArithRMStep A prog sₖ ⟨j, sₖ.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        exact ⟨sₖ, rfl, arithRMHalts_of_step hPA prog hsj
          (arithRMHalts_refl hPA prog ⟨j, sₖ.regs⟩ (hbp.symm.trans hhalt))⟩
    · intro d ih w hid hbw
      have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [(basicLaws_of_model hPA).add_succ] using hid⟩
      rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
      have hu_eq : cSndA A w = encodeRMStateA A s₁ := hbw.symm.trans h1
      rw [hu_eq]
      let w' := cPairA A (succA A (cFstA A w)) (encodeRMStateA A s₂)
      have hid' : addA A (cFstA A w') d = k := by
        simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hid
      have hbw' : betaA A a b (cFstA A w') = cSndA A w' := by
        simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
      rcases ih w' hid' hbw' with ⟨s₂', hs2eq, hh2⟩
      simp only [w', cSndA, pa_cUnpair_cPair hPA] at hs2eq
      rw [← pa_encodeRMState_inj hPA hs2eq] at hh2
      rcases hb' s₁.pc with hEq | ⟨j, hjmp, hbp⟩
      · have hst_p : ArithRMStep A prog s₁ s₂ := by unfold ArithRMStep at hst12 ⊢; rwa [← hEq]
        exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hst_p hh2⟩
      · have hs1j : ArithRMStep A prog s₁ ⟨j, s₁.regs⟩ := by unfold ArithRMStep; rw [hjmp]
        cases hpj : prog j with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hs1j
            (arithRMHalts_refl hPA prog ⟨j, s₁.regs⟩ hpj)⟩
        | _ =>
          have hsj2 : ArithRMStep A prog ⟨j, s₁.regs⟩ s₂ := by
            unfold ArithRMStep at hst12 ⊢
            dsimp only
            rw [hbp, hpj] at hst12
            rw [hpj]
            exact hst12
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog hs1j
            (arithRMHalts_of_step hPA prog hsj2 hh2)⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  rcases hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h0) with ⟨s0', hs0eq, hh0⟩
  simp only [w0, cSndA, pa_cUnpair_cPair hPA] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

end OpenTuring.RegisterMachine.ModelTransfer
