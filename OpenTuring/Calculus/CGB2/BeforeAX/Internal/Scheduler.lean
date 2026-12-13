/- Scheduler arithmetic adapted from Cryptids CProofArith at the revision in OpenTuring/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0. -/
module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.SchedulerBase
@[expose] public section
set_option maxHeartbeats 800000

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

theorem haltsFrom_defined {n : Nat} {start : (Fin n → A) → A}
    (hs : FiniteDefinableFunction L_arith A start) :
    FiniteDefinable L_arith A (fun args => ∃ k a b finish,
      Reaches E k a b (decodeEnumeratorState A (start args)) finish ∧ (stepEnumerator (arithmeticOperations A)) E finish = none) := by
  have k := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((0 : Fin 4).natAdd n)
  have a := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((1 : Fin 4).natAdd n)
  have b := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((2 : Fin 4).natAdd n)
  have finish := FiniteDefinableFunction.proj (L := L_arith) (A := A) ((3 : Fin 4).natAdd n)
  have trace := reaches_defined hPA (E := E) k a b (hs.reindex (Fin.castAdd 4)) finish
  have stopped := enumNone_defined hPA (E := E) finish
  refine FiniteDefinable.equiv (fun args => ?_) ((trace.and stopped).exists_tuple 4)
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨k, a, b, finish, trace, stopped⟩
    refine ⟨![k, a, b, encodeEnumeratorState A finish], ?_⟩
    simpa [pa_decodeEnumeratorState_encode hPA] using And.intro trace stopped
  · rintro ⟨witness, trace, stopped⟩
    exact ⟨witness 0, witness 1, witness 2, decodeEnumeratorState A (witness 3), trace, stopped⟩

macro "scheduler_definition" h:term : tactic => `(tactic|
  repeat' first
  | assumption
  | exact FiniteDefinableFunction.proj _
  | exact FiniteDefinableFunction.const _
  | exact FiniteDefinable.const _
  | apply haltsFrom_defined $h
  | apply reaches_defined $h
  | apply (pa_definableFun2_cPair $h).app₂
  | apply pa_definable_beta $h
  | apply definable_le.app₂
  | apply definable_add.app₂
  | apply FiniteDefinable.all
  | apply FiniteDefinable.ex
  | apply FiniteDefinable.and
  | apply FiniteDefinable.or
  | apply FiniteDefinable.imp)

/-- Any positive pointer `pl` strictly decreases until either halting or reaching `pl = 0`. -/
theorem drain_pl :
    ∀ (pl : A) (np : A) (m : Memory A),
      (∃ k a b stₖ, Reaches E k a b ⟨np, pl, m⟩ stₖ ∧ (stepEnumerator (arithmeticOperations A)) E stₖ = none) ∨
      (∃ k a b : A, ∃ m' : Memory A, Reaches E k a b ⟨np, pl, m⟩ ⟨np, zeroA A, m'⟩) := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun pl => ∀ np zm : A,
      (∃ k a b stₖ, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm))) stₖ ∧ (stepEnumerator (arithmeticOperations A)) E stₖ = none) ∨
      (∃ k a b zm' : A, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm)))
        (decodeEnumeratorState A (cPairA A np (cPairA A (zeroA A) zm')))))) (arguments 0)) := by
    scheduler_definition hPA
  have hall : ∀ (pl np zm : A),
      (∃ k a b stₖ, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm))) stₖ ∧ (stepEnumerator (arithmeticOperations A)) E stₖ = none) ∨
      (∃ k a b zm' : A, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm)))
        (decodeEnumeratorState A (cPairA A np (cPairA A (zeroA A) zm')))) := by
    refine pa_strong_induction hPA (P := fun pl => ∀ (np zm : A),
      (∃ k a b stₖ, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm))) stₖ ∧ (stepEnumerator (arithmeticOperations A)) E stₖ = none) ∨
      (∃ k a b zm' : A, Reaches E k a b
        (decodeEnumeratorState A (cPairA A np (cPairA A pl zm)))
        (decodeEnumeratorState A (cPairA A np (cPairA A (zeroA A) zm'))))) hP ?_
    intro pl ih np zm
    set m := decodeMemory A zm
    have hst_eq : decodeEnumeratorState A (cPairA A np (cPairA A pl zm)) = ⟨np, pl, m⟩ := by
      simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA, m]
    rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeEnumeratorState A ⟨np, zeroA A, m⟩) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, encodeMemory A m, ?_⟩
      rw [hst_eq]
      refine ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
        pa_decodeMemory_encode hPA] using h0
    · have hp1 : succA A p ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero p
      have hsub : subA A (succA A p) (ofNatA A 1) = p := pa_sub_succ_one hPA p
      cases hc : (stepWord (arithmeticOperations A)) E p m with
      | none =>
        left
        rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
            (encodeEnumeratorState A ⟨np, succA A p, m⟩) with ⟨a, b, _, h0⟩
        refine ⟨zeroA A, a, b, ⟨np, succA A p, m⟩, ?_, ?_⟩
        · rw [hst_eq]; exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
        · simp [stepEnumerator, hp1, hsub, hc]
      | some res =>
        rcases res with ⟨pl', mem'⟩
        have hstep : (stepEnumerator (arithmeticOperations A)) E ⟨np, succA A p, m⟩ =
            some ⟨np, pl', mem'⟩ := by
          simp [stepEnumerator, hp1, hsub, hc]
        rcases enum_single hPA hstep with ⟨a₁, b₁, hr1⟩
        have hlt_pl : ltA A pl' (succA A p) :=
          (pa_lt_succ_iff_le hPA).mpr (pa_stepWord_tail_le hPA hc)
        rcases ih pl' hlt_pl np (encodeMemory A mem') with
          ⟨k₂, a₂, b₂, stₖ, hr2, hn⟩ | ⟨k₂, a₂, b₂, zm', hr2⟩
        · left
          have hr2' : Reaches E k₂ a₂ b₂ ⟨np, pl', mem'⟩ stₖ := by
            simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeMemory_encode hPA] using hr2
          rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, stₖ, hr, hn⟩
        · right
          have hr2' : Reaches E k₂ a₂ b₂ ⟨np, pl', mem'⟩
              (decodeEnumeratorState A (cPairA A np (cPairA A (zeroA A) zm'))) := by
            simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
              pa_decodeMemory_encode hPA] using hr2
          rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2' with ⟨a, b, hr⟩
          rw [hst_eq]
          exact ⟨addA A (ofNatA A 1) k₂, a, b, zm', hr⟩
  intro pl np m
  rcases hall pl np (encodeMemory A m) with hhalt | ⟨k, a, b, zm', hr⟩
  · left
    simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeMemory_encode hPA] using hhalt
  · right
    refine ⟨k, a, b, decodeMemory A zm', ?_⟩
    simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
      pa_decodeMemory_encode hPA] using hr

/-- Starting from `(initialState (arithmeticOperations A))`, for every target candidate `N ≥ 2`, either the search halts
earlier or reaches candidate `N` with `pl = 0`. -/
theorem reaches_or_halts (N : A) (hN : leA A (ofNatA A 2) N) :
    Halts E ∨
    ∃ (k a b : A) (m : Memory A), Reaches E k a b ((initialState (arithmeticOperations A))) ⟨N, zeroA A, m⟩ := by
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun d => Halts E ∨
      ∃ k a b zm : A, Reaches E k a b ((initialState (arithmeticOperations A)))
        (decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm))))) (arguments 0)) := by
    rw [← pa_decodeEnumeratorState_encode hPA ((initialState (arithmeticOperations A)))]
    scheduler_definition hPA
  have hall : ∀ d : A,
      Halts E ∨
      ∃ k a b zm : A, Reaches E k a b ((initialState (arithmeticOperations A)))
        (decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm))) := by
    refine pa_induction hPA (P := fun d =>
      Halts E ∨
      ∃ k a b zm : A, Reaches E k a b ((initialState (arithmeticOperations A)))
        (decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm)))) hP ?_ ?_
    · right
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
          (encodeEnumeratorState A ((initialState (arithmeticOperations A)))) with ⟨a, b, _, h0⟩
      refine ⟨zeroA A, a, b, zeroA A, ?_⟩
      have h00 : cPairA A (zeroA A) (zeroA A) = zeroA A := (pa_cPair_eq_zero_iff hPA _ _).mpr ⟨rfl,
        rfl⟩
      have h0u : cUnpairA A (zeroA A) = (zeroA A, zeroA A) := by
        conv_lhs => rw [← h00]
        rw [pa_cUnpair_cPair hPA]
      have hst :
        decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) (zeroA A)) (cPairA A (zeroA A) (zeroA A))) =
          (initialState (arithmeticOperations A)) := by
        simp only [decodeEnumeratorState, decodeMemory, initialState, cFstA, cSndA, pa_cUnpair_cPair hPA,
          (basicLaws_of_model hPA).add_zero, h0u]
      rw [hst]
      exact ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
    · intro d ih
      rcases ih with hhalt | ⟨k₁, a₁, b₁, zm₁, hr1⟩
      · exact Or.inl hhalt
      · set m₁ := decodeMemory A zm₁
        have hst1 : decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) d) (cPairA A (zeroA A) zm₁)) =
            ⟨addA A (ofNatA A 2) d, zeroA A, m₁⟩ := by
          simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA, m₁]
        rw [hst1] at hr1
        set n := addA A (ofNatA A 2) d
        cases hc : (stepWord (arithmeticOperations A)) E (pairC A (zeroA A) n) m₁ with
        | none =>
          left
          refine ⟨k₁, a₁, b₁, ⟨n, zeroA A, m₁⟩, hr1, ?_⟩
          simp [stepEnumerator, hc]
        | some res =>
          rcases res with ⟨pl₁, mem₁⟩
          have hstep : (stepEnumerator (arithmeticOperations A)) E ⟨n, zeroA A, m₁⟩ =
              some ⟨succA A n, pl₁, mem₁⟩ := by
            simp [stepEnumerator, hc]
          rcases enum_single hPA hstep with ⟨a₂, b₂, hr2⟩
          rcases drain_pl hPA pl₁ (succA A n) mem₁ with
            ⟨k₃, a₃, b₃, stₖ, hr3, hn3⟩ | ⟨k₃, a₃, b₃, m₂, hr3⟩
          · left
            rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr12 hr3 with ⟨a, b, hr⟩
            exact ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, stₖ, hr, hn3⟩
          · right
            rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2 with ⟨a12, b12, hr12⟩
            rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr12 hr3 with ⟨a, b, hr⟩
            refine ⟨addA A (addA A k₁ (ofNatA A 1)) k₃, a, b, encodeMemory A m₂, ?_⟩
            have hst_succ : decodeEnumeratorState A (cPairA A (addA A (ofNatA A 2) (succA A d))
                (cPairA A (zeroA A) (encodeMemory A m₂))) = ⟨succA A n, zeroA A, m₂⟩ := by
              simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA,
                pa_decodeMemory_encode hPA,
                (basicLaws_of_model hPA).add_succ, n]
            rw [hst_succ]
            exact hr
  rcases hN with ⟨d, rfl⟩
  rcases hall d with hhalt | ⟨k, a, b, zm, hr⟩
  · exact Or.inl hhalt
  · right
    refine ⟨k, a, b, decodeMemory A zm, ?_⟩
    simpa only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA] using hr


/-- Convert a `TailReaches` trace into an `ArithCEnumReaches` trace keeping `np` constant. -/
theorem enum_of_tail {k a b t₀ m₀ tₖ mₖ : A}
    (htr : TailReaches E k a b t₀ m₀ tₖ mₖ) (np : A) :
    ∃ a' b' : A, Reaches E k a' b' ⟨np, t₀, decodeMemory A m₀⟩ ⟨np, tₖ,
      decodeMemory A mₖ⟩ := by
  let st0Enc := encodeEnumeratorState A ⟨np, t₀, decodeMemory A m₀⟩
  have hP : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => ((fun j => leA A j k → ∃ a' b' : A,
      Reaches E j a' b'
        (decodeEnumeratorState A st0Enc)
        (decodeEnumeratorState A (cPairA A np (betaA A a b j))))) (arguments 0)) := by
    scheduler_definition hPA
  have hall : ∀ j : A, leA A j k → ∃ a' b' : A,
      Reaches E j a' b'
        (decodeEnumeratorState A st0Enc)
        (decodeEnumeratorState A (cPairA A np (betaA A a b j))) := by
    refine pa_induction hPA (P := fun j => leA A j k → ∃ a' b' : A,
      Reaches E j a' b'
        (decodeEnumeratorState A st0Enc)
        (decodeEnumeratorState A (cPairA A np (betaA A a b j)))) hP ?_ ?_
    · intro _
      rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) st0Enc with ⟨a', b', _, h0⟩
      refine ⟨a', b', ?_, fun i hi => False.elim (pa_not_lt_zero hPA i hi), ?_⟩
      · simpa only [pa_encodeEnumeratorState_decode hPA] using h0
      · rw [h0, htr.1]
        simp only [st0Enc, encodeEnumeratorState, encodeMemory, decodeEnumeratorState, decodeMemory, cFstA, cSndA,
          pa_cUnpair_cPair hPA]
    · intro j ih hsj_le
      have hj_lt : ltA A j k := by
        rcases hsj_le with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]⟩
      have hj_le : leA A j k := ((pa_lt_iff_le_and_ne hPA).mp hj_lt).1
      rcases ih hj_le with ⟨a1, b1, hr1⟩
      have hstep_tail := htr.2.1 j hj_lt
      rcases hstep_tail with ⟨w, hw1, hcmd⟩
      have hdec_j : decodeEnumeratorState A (cPairA A np (betaA A a b j)) =
          ⟨np, succA A w, decodeMemory A (cSndA A (betaA A a b j))⟩ := by
        simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA]
        exact congrArg (fun t => EnumeratorState.mk np t _) hw1
      have hdec_sj : decodeEnumeratorState A (cPairA A np (betaA A a b (succA A j))) =
          ⟨np, cFstA A (betaA A a b (succA A j)),
            decodeMemory A (cSndA A (betaA A a b (succA A j)))⟩ := by
        simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA]
      have henum : (stepEnumerator (arithmeticOperations A)) E (decodeEnumeratorState A (cPairA A np (betaA A a b j))) =
          some (decodeEnumeratorState A (cPairA A np (betaA A a b (succA A j)))) := by
        rw [hdec_j, hdec_sj]
        unfold stepEnumerator
        dsimp only
        simp only [ite_eq_right ((basicLaws_of_model hPA).succ_ne_zero w), pa_sub_succ_one hPA w, hcmd, Option.map_some]
      rcases enum_single hPA henum with ⟨a2, b2, hr2⟩
      rcases OpenTuring.Arithmetic.BetaTraces.trans hPA hr1 hr2 with ⟨a', b', hr'⟩
      refine ⟨a', b', ?_⟩
      simpa only [Reaches, pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero] using hr'
  rcases hall k (pa_le_refl hPA k) with ⟨a', b', hr⟩
  rw [pa_decodeEnumeratorState_encode hPA, htr.2.2] at hr
  simp only [decodeEnumeratorState, cFstA, cSndA, pa_cUnpair_cPair hPA] at hr
  exact ⟨a', b', hr⟩


end OpenTuring.Calculus.CGB2.BeforeAX.Internal
