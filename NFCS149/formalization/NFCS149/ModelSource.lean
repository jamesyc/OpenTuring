module

public import NFCS149.ModelCommand
public import OpenTuring.RegisterMachine.ModelMacros.Iteration

/-! The source command loop as a definable arithmetic iteration.

The two phases are the actual command entry and the stack/refill test. Source
stacks and words are arithmetic codes, so this semantics also describes
nonstandard runs. The emission function is the uniquely specified internally
finite row generator; it is not an externally iterated list.
-/

@[expose] public section
namespace NFCS149.ModelSource

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A]
local notation "𝟘" => zeroA A
local notation "𝟙" => ofNatA A 1
local notation "S" => succA A
local infixl:65 " +ₐ " => addA A

noncomputable def code (phase top parameter cache stack word : A) : A :=
  pairC A phase (pairC A top (pairC A parameter (pairC A cache (pairC A stack word))))

noncomputable def phase (state : A) : A := fstC A state
noncomputable def top (state : A) : A := fstC A (sndC A state)
noncomputable def parameter (state : A) : A := fstC A (sndC A (sndC A state))
noncomputable def cache (state : A) : A := fstC A (sndC A (sndC A (sndC A state)))
noncomputable def stack (state : A) : A := fstC A (sndC A (sndC A (sndC A (sndC A state))))
noncomputable def word (state : A) : A := sndC A (sndC A (sndC A (sndC A (sndC A state))))

open Classical in
noncomputable def native (state : A) : ArithRMState A 8 2177 :=
  ⟨if phase state = 𝟘 then label 0 else label 8,
    bank 𝟘 (top state) 𝟘 (parameter state) (cache state) 𝟘 (stack state) (word state)⟩

open Classical in
noncomputable def resume (top parameter cache stack word : A) : A :=
  if stack = 𝟘 then code 𝟙 𝟘 parameter 𝟘 (pairC A (S cache) 𝟘) (word +ₐ cache)
  else code 𝟙 top parameter cache stack word

variable (hPA : A ⊨ PA)

open Classical in
noncomputable def command (top parameter cache stack word : A) : A :=
  let tag := fstC A word
  let immediate := fstC A (sndC A word)
  let rest := sndC A (sndC A word)
  let parameter' := parameter +ₐ immediate
  if tag = 𝟘 then code 𝟘 top parameter' (fstC A stack) (sndC A stack) rest
  else if tag = 𝟙 then
    code 𝟘 (if cache = ModelCompare.implication top parameter' then parameter' else 𝟘)
      𝟘 (fstC A stack) (sndC A stack) rest
  else
    let rank := subA A (subA A tag 𝟙) 𝟙
    let output := ModelRows.output hPA parameter' rank (S cache)
      (ModelCalculus.header cache) (pairC A top stack)
    code 𝟘 𝟘 𝟘 (fstC A output) (sndC A output) rest

open Classical in
noncomputable def next (state : A) : A :=
  if phase state = 𝟘 then resume (top state) (parameter state) (cache state) (stack state) (word state)
  else command hPA (top state) (parameter state) (cache state) (stack state) (word state)

def alarm (state : A) : Prop :=
  phase state ≠ 𝟘 ∧ fstC A (word state) = 𝟘 ∧ cache state = ofNatA A 2

include hPA

theorem native_waiting (top parameter cache stack word : A) :
    native (code 𝟘 top parameter cache stack word) =
      ⟨label 0, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩ := by
  simp only [native, phase, ModelSource.top, ModelSource.parameter, ModelSource.cache,
    ModelSource.stack, ModelSource.word, code,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA, ite_true]

theorem native_ready (top parameter cache stack word : A) :
    native (code 𝟙 top parameter cache stack word) =
      ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩ := by
  simp only [native, phase, ModelSource.top, ModelSource.parameter, ModelSource.cache,
    ModelSource.stack, ModelSource.word, code,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    show 𝟙 ≠ 𝟘 from (basicLaws_of_model hPA).succ_ne_zero 𝟘, ite_false]

private theorem decode (word : A) :
    pairC A (fstC A word) (pairC A (fstC A (sndC A word)) (sndC A (sndC A word))) = word := by
  rw [pa_pairC_unpairC hPA, pa_pairC_unpairC hPA]

theorem resume_continuation (top parameter cache stack word : A) :
    Continuation program ⟨label 0, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩
      (native (resume top parameter cache stack word)) := by
  classical
  by_cases empty : stack = 𝟘
  · subst stack
    rw [resume, ite_eq_left (rfl : 𝟘 = 𝟘), native_ready hPA]
    exact ModelWord.refill hPA top 𝟘 parameter cache word
  · rw [resume, ite_eq_right empty, native_ready hPA]
    exact ModelWord.resume_nonzero hPA top 𝟘 parameter cache stack word empty

theorem command_continuation (top parameter cache stack word : A)
    (safe : fstC A word = 𝟘 → cache ≠ ofNatA A 2) :
    Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack word⟩
      (native (command hPA top parameter cache stack word)) := by
  classical
  by_cases pop : fstC A word = 𝟘
  · simp only [command]
    rw [ite_eq_left pop, native_waiting hPA]
    have ran := ModelCommand.pop hPA top parameter cache stack (fstC A (sndC A word))
      (sndC A (sndC A word)) (safe pop)
    have wordEq : pairC A 𝟘 (pairC A (fstC A (sndC A word)) (sndC A (sndC A word))) = word :=
      by simpa only [pop] using decode hPA word
    rw [wordEq] at ran
    exact ran
  · by_cases compare : fstC A word = 𝟙
    · simp only [command]
      rw [ite_eq_right pop, ite_eq_left compare, native_waiting hPA]
      have ran := ModelCommand.compare hPA top parameter cache stack (fstC A (sndC A word))
        (sndC A (sndC A word))
      have wordEq : pairC A 𝟙 (pairC A (fstC A (sndC A word)) (sndC A (sndC A word))) = word :=
        by simpa only [compare] using decode hPA word
      rw [wordEq] at ran
      exact ran
    · obtain ⟨rank, tag⟩ : ∃ rank, fstC A word = S (S rank) := by
        rcases pa_cases hPA (fstC A word) with zero | ⟨pred, first⟩
        · exact (pop zero).elim
        · rcases pa_cases hPA pred with zero | ⟨rank, second⟩
          · exact (compare (by rw [first, zero]; rfl)).elim
          · exact ⟨rank, by rw [first, second]⟩
      obtain ⟨output, generated, ran⟩ := ModelCommand.emit hPA top parameter cache stack
        (fstC A (sndC A word)) rank (sndC A (sndC A word))
      have outputEq := ModelRows.generated_unique hPA generated
        (ModelRows.output_spec hPA (parameter +ₐ fstC A (sndC A word)) rank (S cache)
          (ModelCalculus.header cache) (pairC A top stack))
      rw [outputEq, ← tag, decode hPA] at ran
      simp only [command]
      rw [ite_eq_right pop, ite_eq_right compare, tag, pa_sub_succ_one hPA,
        pa_sub_succ_one hPA, native_waiting hPA]
      exact ran

theorem advance (state : A) (safe : ¬alarm state) :
    Continuation program (native state) (native (next hPA state)) := by
  classical
  by_cases waiting : phase state = 𝟘
  · simpa only [native, next, waiting, ite_true] using
      resume_continuation hPA (top state) (parameter state) (cache state) (stack state) (word state)
  · have clean : fstC A (word state) = 𝟘 → cache state ≠ ofNatA A 2 :=
      fun pop observed => safe ⟨waiting, pop, observed⟩
    simpa only [native, next, waiting, ite_false] using
      command_continuation hPA (top state) (parameter state) (cache state) (stack state) (word state) clean

theorem alarm_halts (state : A) (hit : alarm state) : ArithRMHalts A program (native state) := by
  have ran := ModelCommand.pop_halts hPA (top state) (parameter state) (stack state)
    (fstC A (sndC A (word state))) (sndC A (sndC A (word state)))
  have wordEq : pairC A 𝟘 (pairC A (fstC A (sndC A (word state)))
      (sndC A (sndC A (word state)))) = word state :=
    by simpa only [hit.2.1] using decode hPA (word state)
  rw [wordEq, ← hit.2.2] at ran
  simpa only [native, hit.1, ite_false] using ran

omit hPA in
theorem live (state : A) : program (native state).pc ≠ .halt := by
  classical
  by_cases waiting : phase state = 𝟘
  · simp only [native, waiting, ite_true]
    rw [MacroCertificate.instruction_0]
    intro impossible
    cases impossible
  · simp only [native, waiting, ite_false]
    rw [MacroCertificate.instruction_8]
    intro impossible
    cases impossible

private theorem resume_pc (top parameter cache stack word : A) :
    (native (resume top parameter cache stack word)).pc = label 8 := by
  classical
  by_cases empty : stack = 𝟘 <;>
    simp only [resume, empty, ite_true, ite_false, native_ready hPA]

private theorem command_pc (top parameter cache stack word : A) :
    (native (command hPA top parameter cache stack word)).pc = label 0 := by
  classical
  simp only [command]
  split
  · rw [native_waiting hPA]
  · split <;> rw [native_waiting hPA]

theorem progress (state : A) : native state ≠ native (next hPA state) := by
  classical
  intro same
  have positions := congrArg ArithRMState.pc same
  by_cases waiting : phase state = 𝟘
  · have target : (native (next hPA state)).pc = label 8 := by
      rw [next, ite_eq_left waiting, resume_pc hPA]
    rw [target] at positions
    have different : label 0 ≠ label 8 := by decide +kernel
    exact different (by simpa only [native, waiting, ite_true] using positions)
  · have target : (native (next hPA state)).pc = label 0 := by
      rw [next, ite_eq_right waiting, command_pc hPA]
    rw [target] at positions
    have different : label 8 ≠ label 0 := by decide +kernel
    exact different (by simpa only [native, waiting, ite_false] using positions)

end NFCS149.ModelSource
