module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Arithmetic
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
public import OpenTuring.Arithmetic.BetaTraces
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

theorem tail_some_zero (m : Memory A) : TailExecSome E (zeroA A) m m := by
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.refl (R := TailStepCode E) hPA (cPairA A (zeroA A) (encodeMemory A m))
  exact ⟨zeroA A, a, b, trace⟩

theorem tail_step {w tail : A} {m out : Memory A} (step : (stepWord (arithmeticOperations A)) E w m = some (tail, out)) :
    ∃ a b, TailReaches E (ofNatA A 1) a b (succA A w) (encodeMemory A m) tail (encodeMemory A out) := by
  apply OpenTuring.Arithmetic.BetaTraces.single hPA
  refine ⟨w, by simp only [cFstA, pa_cUnpair_cPair hPA], ?_⟩
  simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeMemory_encode hPA] using step

theorem tail_some_cons {w tail : A} {start mid finish : Memory A}
    (step : (stepWord (arithmeticOperations A)) E w start = some (tail, mid)) (rest : TailExecSome E tail mid finish) :
    TailExecSome E (succA A w) start finish := by
  obtain ⟨a, b, first⟩ := tail_step hPA step
  obtain ⟨n, c, d, second⟩ := rest
  obtain ⟨e, f, together⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA first second
  exact ⟨addA A (ofNatA A 1) n, e, f, together⟩

theorem tail_none_stop {w : A} {start : Memory A} (step : (stepWord (arithmeticOperations A)) E w start = none) :
    TailExecNone E (succA A w) start := by
  obtain ⟨a, b, trace⟩ := OpenTuring.Arithmetic.BetaTraces.refl (R := TailStepCode E) hPA (cPairA A (succA A w) (encodeMemory A start))
  exact ⟨zeroA A, a, b, w, encodeMemory A start, trace, by simpa only [pa_decodeMemory_encode hPA] using step⟩

theorem tail_none_cons {w tail : A} {start mid : Memory A}
    (step : (stepWord (arithmeticOperations A)) E w start = some (tail, mid)) (rest : TailExecNone E tail mid) :
    TailExecNone E (succA A w) start := by
  obtain ⟨a, b, first⟩ := tail_step hPA step
  obtain ⟨n, c, d, lastWord, lastMem, second, stopped⟩ := rest
  obtain ⟨e, f, together⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA first second
  exact ⟨addA A (ofNatA A 1) n, e, f, lastWord, lastMem, together, stopped⟩

/-- A continuation may request either a final memory or actual halting. The
halting case is retained separately, so compilation cannot lose it in a
disjunction with successful termination. -/
def TailOutcome (E : AxiomPrefix A) (tail : A) (start : Memory A) : Option (Memory A) → Prop
  | none => TailExecNone E tail start
  | some finish => TailRunsTo E tail start finish

omit hPA in
theorem outcome_halt {tail : A} {start : Memory A} {finish : Option (Memory A)}
    (stopped : TailExecNone E tail start) : TailOutcome E tail start finish := by
  cases finish with
  | none => exact stopped
  | some => exact Or.inr stopped

theorem outcome_cons {w tail : A} {start mid : Memory A} {finish : Option (Memory A)}
    (step : (stepWord (arithmeticOperations A)) E w start = some (tail, mid)) (rest : TailOutcome E tail mid finish) :
    TailOutcome E (succA A w) start finish := by
  cases finish with
  | none => exact tail_none_cons hPA step rest
  | some =>
    exact rest.elim
      (fun h => Or.inl (tail_some_cons hPA step h))
      (fun h => Or.inr (tail_none_cons hPA step h))

theorem outcome_cmd {cmd : Command A} {tail : A} {start mid : Memory A} {finish : Option (Memory A)}
    (noFallthrough : ∀ a x y, cmd = .ax a x y → a ≠ addA A start.d x)
    (step : (stepCommand (arithmeticOperations A)) E cmd start = some mid) (rest : TailOutcome E tail mid finish) :
    TailOutcome E ((consCommand (arithmeticOperations A)) cmd tail) start finish := by
  apply outcome_cons hPA (rest := rest)
  simp only [stepWord, pa_decodeStep_wrapCommand hPA, step, Option.map_some]
  cases cmd with
  | shift | mp => rfl
  | ax a x y => simp only [parsedOutput, noFallthrough a x y rfl, ite_false]

theorem outcome_shift {t x w d h tail : A} {finish : Option (Memory A)}
    (rest : TailOutcome E tail ⟨h, w, d, x⟩ finish) :
    TailOutcome E ((consCommand (arithmeticOperations A)) .shift tail) ⟨t, pairC A x w, d, h⟩ finish := by
  classical
  by_cases stopped : addA A t h = ofNatA A 1
  · apply outcome_halt
    apply tail_none_stop hPA
    simp [stepWord, pa_decodeStep_wrapCommand hPA, stepCommand, stopped]
  · apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
    simp [stepCommand, shiftMemory, stopped, pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem outcome_mp_eq {t w d x tail : A} {finish : Option (Memory A)}
    (rest : TailOutcome E tail ⟨addA A d x, pairC A (zeroA A) w, addA A d x, zeroA A⟩ finish) :
    TailOutcome E ((consCommand (arithmeticOperations A)) (.mp x) tail) ⟨t, w, d, cISwA A t (addA A d x)⟩ finish := by
  apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCommand]

theorem outcome_mp_ne {t w d h x tail : A} {finish : Option (Memory A)}
    (different : h ≠ cISwA A t (addA A d x))
    (rest : TailOutcome E tail ⟨zeroA A, w, addA A d x, zeroA A⟩ finish) :
    TailOutcome E ((consCommand (arithmeticOperations A)) (.mp x) tail) ⟨t, w, d, h⟩ finish := by
  apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCommand, different]

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
