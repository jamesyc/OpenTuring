module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Scheduler
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

/-- The scheduler either halts earlier or opens the requested internal tail. -/
theorem reaches_fresh_tail (N : A) (bound : leA A (ofNatA A 2) N) :
    Halts E ∨ ∃ k a b m, Reaches E k a b ((initialState (arithmeticOperations A))) ⟨succA A N,N,m⟩ := by
  classical
  obtain stopped | ⟨k,a,b,m,run⟩ := reaches_or_halts hPA (E := E) N bound
  · exact Or.inl stopped
  · have decode := pa_decodeStep_shift hPA N
    unfold wrapCommand at decode
    cases step : stepCommand (arithmeticOperations A) E .shift m with
    | none =>
      left
      refine ⟨k,a,b,_,run,?_⟩
      simp only [stepEnumerator, ↓reduceIte, stepWord, decode, step, Option.map_none]
    | some out =>
      right
      have edge : (stepEnumerator (arithmeticOperations A)) E ⟨N,zeroA A,m⟩ = some ⟨succA A N,N,out⟩ := by
        simp only [stepEnumerator, ↓reduceIte, stepWord, decode, step, Option.map_some, parsedOutput]
      obtain ⟨c,d,advanced⟩ := enum_single hPA edge
      obtain ⟨e,f,total⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA run advanced
      exact ⟨_,e,f,out,total⟩

theorem uniform_shift {word : A} (runs : ∀ m : Memory A, TailExecNone E word m) :
    ∀ m : Memory A, TailExecNone E ((consCommand (arithmeticOperations A)) .shift word) m := by
  intro m
  change TailExecNone E (succA A ((wrapCommand (arithmeticOperations A)) .shift word)) m
  cases step : stepCommand (arithmeticOperations A) E .shift m with
  | none =>
    apply tail_none_stop hPA
    simp only [stepWord, pa_decodeStep_wrapCommand hPA, step, Option.map_none]
  | some out =>
    apply tail_none_cons hPA (rest := runs out)
    simp only [stepWord, pa_decodeStep_wrapCommand hPA, step, Option.map_some, parsedOutput]

private theorem padded_bound (word : A) :
    leA A (ofNatA A 2) ((consCommand (arithmeticOperations A)) .shift ((consCommand (arithmeticOperations A)) .shift word)) := by
  have lower : leA A (ofNatA A 1) ((consCommand (arithmeticOperations A)) .shift word) := by
    change leA A (succA A (zeroA A)) (succA A (pairC A (zeroA A) word))
    obtain ⟨d,hd⟩ := pa_zero_le hPA (pairC A (zeroA A) word)
    exact ⟨d,by rw [pa_succ_add hPA,hd]⟩
  obtain ⟨d,hd⟩ := pa_le_trans hPA lower
    (pa_right_le_pairC hPA (zeroA A) ((consCommand (arithmeticOperations A)) .shift word))
  change leA A (succA A (ofNatA A 1))
    (succA A (pairC A (zeroA A) ((consCommand (arithmeticOperations A)) .shift word)))
  exact ⟨d,by rw [pa_succ_add hPA,hd]⟩

/-- Any internally coded word which halts from every memory is eventually
tested. Two harmless SHIFT prefixes supply the scheduler's lower bound. -/
theorem halts_of_uniform_tail {word : A} (runs : ∀ m : Memory A, TailExecNone E word m) :
    Halts E := by
  let padded := (consCommand (arithmeticOperations A)) .shift ((consCommand (arithmeticOperations A)) .shift word)
  have all : ∀ m : Memory A, TailExecNone E padded m := uniform_shift hPA (uniform_shift hPA runs)
  obtain stopped | ⟨k,a,b,m,run⟩ := reaches_fresh_tail hPA (E := E) padded (padded_bound hPA word)
  · exact stopped
  · obtain ⟨n,c,d,w,last,tail,stop⟩ := all m
    obtain ⟨e,f,continued⟩ := enum_of_tail hPA tail (succA A padded)
    rw [pa_decodeMemory_encode hPA] at continued
    obtain ⟨g,h,total⟩ := OpenTuring.Arithmetic.BetaTraces.trans hPA run continued
    refine ⟨_,g,h,_,total,?_⟩
    simp only [stepEnumerator,ite_eq_right ((basicLaws_of_model hPA).succ_ne_zero w),pa_sub_succ_one hPA,
      stop,Option.map_none]

theorem halts_of_halting_word (word : ∃ w : A, ∀ m : Memory A, TailExecNone E w m) : Halts E :=
  word.elim fun _ runs => halts_of_uniform_tail hPA runs

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
