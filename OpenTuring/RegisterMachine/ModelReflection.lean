/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.BetaTraces.Segments
import OpenTuring.Arithmetic.Model.FinitePropagation
public import OpenTuring.RegisterMachine.ModelTransfer

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelTransfer

open OpenTuring.Arithmetic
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
  exact BetaTraces.shift_agree (R := ArithRMStepCode A prog) hPA (arithRMStepCode_det hPA)
    h1 hmid h2

/-- Once an `ArithRMReaches` trace hits a `.halt` state `s_h`, it stays constant at `s_h`. -/
theorem arithRMReaches_halted_const {R P : ℕ} {prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)}
    {m a b t : A} {s₀ s₁ s_h : ArithRMState A R P}
    (hr : ArithRMReaches A prog m a b s₀ s₁)
    (ht : betaA A a b t = encodeRMStateA A s_h)
    (hh : prog s_h.pc = .halt) :
    ∀ d : A, leA A (addA A t d) m → betaA A a b (addA A t d) = encodeRMStateA A s_h := by
  exact BetaTraces.fixed_suffix (R := ArithRMStepCode A prog) hPA (arithRMStepCode_det hPA)
    hr ht ⟨s_h, s_h, rfl, rfl, by unfold ArithRMStep; rw [hh]⟩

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
  have live : encodeRMStateA A s' ≠ encodeRMStateA A s_halt := by
    intro eq
    apply hs'_live
    rw [pa_encodeRMState_inj hPA eq, hhalt]
  obtain ⟨d, _, fits, hit, strict⟩ := BetaTraces.advance (R := ArithRMStepCode A prog) hPA
    (arithRMStepCode_det hPA) hhalt_tr
    ⟨s_halt, s_halt, rfl, rfl, by unfold ArithRMStep; rw [hhalt]⟩ hid hcur hreach live
  refine ⟨d, fits, hit, strict (fun eq => hne (pa_encodeRMState_inj hPA ?_))⟩
  rwa [eq, (basicLaws_of_model hPA).add_zero, hcur] at hit

theorem arithRMHalts_of_step_bwd {R P : ℕ} (prog : Program (Fin R) (Fin P))
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog s₁ := by
  obtain ⟨k, a, b, sₖ, trace, hp⟩ := hh
  rcases pa_cases hPA k with rfl | ⟨k', rfl⟩
  · have hsk : s₀ = sₖ := pa_encodeRMState_inj hPA (trace.1.symm.trans trace.2.2)
    rw [← hsk] at hp
    have hs1 : s₁ = s₀ := by unfold ArithRMStep at hs; rw [hp] at hs; exact hs
    subst hs1
    exact arithRMHalts_refl hPA prog s₁ hp
  · obtain ⟨mid, c, d, edge, tail⟩ := BetaTraces.uncons hPA trace
    have atMid : mid = encodeRMStateA A s₁ :=
      arithRMStepCode_det hPA edge ⟨s₀, s₁, rfl, rfl, hs⟩
    rw [atMid] at tail
    exact ⟨k', c, d, sₖ, tail, hp⟩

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
  have closes : ArithRMHaltsCode A prog (betaA A a b (zeroA A)) := by
    refine FinitePropagation.backward_beta hPA (P := fun _ u => ArithRMHaltsCode A prog u)
      (Definable2.of_right (pa_definable1_arithRMHaltsCode hPA prog)) a b k ?_ ?_
    · intro i hi later
      obtain ⟨s₁, s₂, atFirst, atNext, edge⟩ := hsteps i hi
      rw [atFirst]
      rw [atNext] at later
      obtain ⟨t, code, halted⟩ := later
      have same := pa_encodeRMState_inj hPA code
      subst t
      rcases hb' s₁.pc with same | ⟨j, jump, inlined⟩
      · have step : ArithRMStep A prog s₁ s₂ := by
          unfold ArithRMStep at edge ⊢
          rwa [← same]
        exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog step halted⟩
      · have first : ArithRMStep A prog s₁ ⟨j, s₁.regs⟩ := by
          unfold ArithRMStep
          rw [jump]
        have rest : ArithRMHalts A prog ⟨j, s₁.regs⟩ := by
          cases row : prog j with
          | halt => exact arithRMHalts_refl hPA prog _ row
          | _ =>
            apply arithRMHalts_of_step hPA prog _ halted
            unfold ArithRMStep at edge ⊢
            dsimp only
            rw [inlined, row] at edge
            rw [row]
            exact edge
        exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog first rest⟩
    · rw [hk]
      rcases hb' sₖ.pc with same | ⟨j, jump, inlined⟩
      · exact ⟨sₖ, rfl, arithRMHalts_refl hPA prog sₖ (same.symm.trans hhalt)⟩
      · have step : ArithRMStep A prog sₖ ⟨j, sₖ.regs⟩ := by
          unfold ArithRMStep
          rw [jump]
        exact ⟨sₖ, rfl, arithRMHalts_of_step hPA prog step
          (arithRMHalts_refl hPA prog _ (inlined.symm.trans hhalt))⟩
  rw [h0] at closes
  obtain ⟨t, code, halted⟩ := closes
  rwa [pa_encodeRMState_inj hPA code]

end OpenTuring.RegisterMachine.ModelTransfer
