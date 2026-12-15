module

public import NFCS149.ModelCompare

/-! Actual word decoding, alarm observation, stack pop, and refill in PA models.
All register arguments range over the full model. Each nonhalting macro has
an internal trace and transports internal halting in both directions.
-/

@[expose] public section
namespace NFCS149.ModelWord

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
local notation "𝟘" => zeroA A
local notation "S" => succA A
local infixl:65 " +ₐ " => addA A

theorem first_field (top rank parameter cache stack word : A) :
    Continuation program ⟨label 8, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
      ⟨label 18, bank 𝟘 top (rank +ₐ fstC A word) parameter cache 𝟘 stack (sndC A word)⟩ := by
  refine (unpair_word hPA MacroCertificate.unpair_8 top rank parameter cache stack word).trans hPA ?_
  have view : TwoView (fun work rank => bank 𝟘 top rank parameter cache work stack (sndC A word)) 5 2 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_R]
  exact ModelMacros.move hPA MacroCertificate.move_16.1 MacroCertificate.move_16.2 _ view _ rank

theorem second_field (top rank parameter cache stack word : A) :
    Continuation program ⟨label 18, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
      ⟨label 28, bank 𝟘 top rank (parameter +ₐ fstC A word) cache 𝟘 stack (sndC A word)⟩ := by
  refine (unpair_word hPA MacroCertificate.unpair_18 top rank parameter cache stack word).trans hPA ?_
  have view : TwoView (fun work parameter => bank 𝟘 top rank parameter cache work stack (sndC A word)) 5 3 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_B]
  exact ModelMacros.move hPA MacroCertificate.move_26.1 MacroCertificate.move_26.2 _ view _ parameter

theorem fields (top parameter cache stack tag immediate word : A) :
    Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack
      (pairC A tag (pairC A immediate word))⟩
      ⟨label 28, bank 𝟘 top tag (parameter +ₐ immediate) cache 𝟘 stack word⟩ := by
  have first := first_field hPA top 𝟘 parameter cache stack (pairC A tag (pairC A immediate word))
  simp only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, pa_zero_add hPA] at first
  have second := second_field hPA top tag parameter cache stack (pairC A immediate word)
  simp only [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at second
  exact first.trans hPA second

theorem pop_cache (top rank parameter head tail word : A) :
    Continuation program ⟨label 1978, bank 𝟘 top rank parameter 𝟘 𝟘 (pairC A head tail) word⟩
      ⟨label 0, bank 𝟘 top rank parameter head 𝟘 tail word⟩ := by
  have pop := unpair_stack hPA MacroCertificate.unpair_1978 top rank parameter 𝟘
    (pairC A head tail) word
  simp only [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at pop
  refine pop.trans hPA ?_
  have view : TwoView (fun work cache => bank 𝟘 top rank parameter cache work tail word) 5 4 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_C]
  simpa only [pa_zero_add hPA] using ModelMacros.move hPA MacroCertificate.move_1986.1
    MacroCertificate.move_1986.2 _ view head 𝟘

theorem resume_nonzero (top rank parameter cache stack word : A) (live : stack ≠ 𝟘) :
    Continuation program ⟨label 0, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
      ⟨label 8, bank 𝟘 top rank parameter cache 𝟘 stack word⟩ := by
  rcases pa_cases hPA stack with zero | ⟨stack, rfl⟩
  · exact (live zero).elim
  · refine (Continuation.dec hPA MacroCertificate.instruction_0 _ stack rfl).trans hPA ?_
    rw [set_S]
    refine (Continuation.inc hPA MacroCertificate.instruction_1 _).trans hPA ?_
    have read : bank 𝟘 top rank parameter cache 𝟘 stack word 0 = 𝟘 := rfl
    rw [read, set_O]
    have view : TwoView (fun out stack => bank out top rank parameter cache 𝟘 stack word) 0 6 := by
      constructor <;> intros <;> first | rfl | simp only [set_O, set_S]
    simpa only [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero] using
      ModelMacros.move hPA MacroCertificate.move_3002.1 MacroCertificate.move_3002.2 _ view (S 𝟘) stack

/-- Every incoming cache except the model's numeral two passes the alarm. -/
theorem safe_alarm (top rank parameter cache stack word : A) (safe : cache ≠ ofNatA A 2) :
    Continuation program ⟨label 1971, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
      ⟨label 1978, bank 𝟘 top rank parameter 𝟘 𝟘 stack word⟩ := by
  have clearCache (cache : A) :
      Continuation program ⟨label 1977, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
        ⟨label 1978, bank 𝟘 top rank parameter 𝟘 𝟘 stack word⟩ :=
    ModelMacros.clear hPA MacroCertificate.instruction_1977
      (fun cache => bank 𝟘 top rank parameter cache 𝟘 stack word)
      (fun _ => rfl) (fun _ _ => set_C ..) cache
  rcases pa_cases hPA cache with rfl | ⟨cache, rfl⟩
  · exact (Continuation.zero hPA MacroCertificate.instruction_1971 _ rfl).trans hPA (clearCache 𝟘)
  · refine (Continuation.dec hPA MacroCertificate.instruction_1971 _ cache rfl).trans hPA ?_
    rw [set_C]
    rcases pa_cases hPA cache with rfl | ⟨cache, rfl⟩
    · exact (Continuation.zero hPA MacroCertificate.instruction_1972 _ rfl).trans hPA (clearCache 𝟘)
    · refine (Continuation.dec hPA MacroCertificate.instruction_1972 _ cache rfl).trans hPA ?_
      rw [set_C]
      rcases pa_cases hPA cache with rfl | ⟨cache, rfl⟩
      · exact (safe rfl).elim
      · refine (Continuation.dec hPA MacroCertificate.instruction_1973 _ cache rfl).trans hPA ?_
        rw [set_C]
        exact clearCache cache

theorem alarm (top rank parameter stack word : A) :
    Continuation program ⟨label 1971, bank 𝟘 top rank parameter (ofNatA A 2) 𝟘 stack word⟩
      ⟨label 1976, bank 𝟘 top rank parameter 𝟘 𝟘 stack word⟩ := by
  refine (Continuation.dec hPA MacroCertificate.instruction_1971 _ (ofNatA A 1) rfl).trans hPA ?_
  rw [set_C]
  refine (Continuation.dec hPA MacroCertificate.instruction_1972 _ 𝟘 rfl).trans hPA ?_
  rw [set_C]
  exact Continuation.zero hPA MacroCertificate.instruction_1973 _ rfl

theorem alarm_halts (top rank parameter stack word : A) :
    ArithRMHalts A program ⟨label 1971, bank 𝟘 top rank parameter (ofNatA A 2) 𝟘 stack word⟩ :=
  (alarm hPA top rank parameter stack word).mpr
    (ModelTransfer.arithRMHalts_refl hPA program _ MacroCertificate.instruction_1976)

theorem zero_pop (top parameter cache head tail : A) (safe : cache ≠ ofNatA A 2) :
    Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 (pairC A head tail) 𝟘⟩
      ⟨label 0, bank 𝟘 top 𝟘 parameter head 𝟘 tail 𝟘⟩ := by
  have first := first_field hPA top 𝟘 parameter cache (pairC A head tail) 𝟘
  simp only [pa_fstC_zero hPA, pa_sndC_zero hPA, pa_zero_add hPA] at first
  refine first.trans hPA ?_
  have second := second_field hPA top 𝟘 parameter cache (pairC A head tail) 𝟘
  simp only [pa_fstC_zero hPA, pa_sndC_zero hPA, (basicLaws_of_model hPA).add_zero] at second
  refine second.trans hPA ?_
  refine (Continuation.zero hPA MacroCertificate.instruction_28 _ rfl).trans hPA ?_
  refine (safe_alarm hPA top 𝟘 parameter cache (pairC A head tail) 𝟘 safe).trans hPA ?_
  exact pop_cache hPA top 𝟘 parameter head tail 𝟘

/-- The entire refill count loop terminates at its exact arithmetic output. -/
theorem refill_loop (cache top rank parameter word : A) :
    Continuation program ⟨label 3, bank 𝟘 top rank parameter cache 𝟘 𝟘 word⟩
      ⟨label 10001, bank 𝟘 (S (top +ₐ cache)) rank parameter 𝟘 𝟘 𝟘 (word +ₐ cache)⟩ := by
  have defined : Definable1 A (fun cache => ∀ top word,
      Continuation program ⟨label 3, bank 𝟘 top rank parameter cache 𝟘 𝟘 word⟩
        ⟨label 10001, bank 𝟘 (S (top +ₐ cache)) rank parameter 𝟘 𝟘 𝟘 (word +ₐ cache)⟩) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    exact Continuation.defined hPA _ _ _ _
      (bank_defined (.const _) (.proj 1) (.const rank) (.const parameter) (.proj 0)
        (.const _) (.const _) (.proj 2))
      (bank_defined (.const _)
        (FiniteDefinableFunction.comp definable_succ (definable_add.app₂ (.proj 1) (.proj 0)))
        (.const rank) (.const parameter) (.const _) (.const _) (.const _)
        (definable_add.app₂ (.proj 2) (.proj 0)))
  refine Definable1.induction hPA defined ?_ ?_ cache top word
  · intro top word
    refine (Continuation.inc hPA MacroCertificate.instruction_3 _).trans hPA ?_
    have read : bank 𝟘 top rank parameter 𝟘 𝟘 𝟘 word 1 = top := rfl
    rw [read, set_T]
    simpa only [(basicLaws_of_model hPA).add_zero] using
      Continuation.zero hPA MacroCertificate.instruction_4
        (bank 𝟘 (S top) rank parameter 𝟘 𝟘 𝟘 word) rfl
  · intro cache ih top word
    refine (Continuation.inc hPA MacroCertificate.instruction_3 _).trans hPA ?_
    have readT : bank 𝟘 top rank parameter (S cache) 𝟘 𝟘 word 1 = top := rfl
    rw [readT, set_T]
    refine (Continuation.dec hPA MacroCertificate.instruction_4 _ cache rfl).trans hPA ?_
    rw [set_C]
    refine (Continuation.inc hPA MacroCertificate.instruction_5 _).trans hPA ?_
    have readW : bank 𝟘 (S top) rank parameter cache 𝟘 𝟘 word 7 = word := rfl
    rw [readW, set_W]
    simpa only [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ] using ih (S top) (S word)

theorem refill (top rank parameter cache word : A) :
    Continuation program ⟨label 0, bank 𝟘 top rank parameter cache 𝟘 𝟘 word⟩
      ⟨label 8, bank 𝟘 𝟘 rank parameter 𝟘 𝟘 (pairC A (S cache) 𝟘) (word +ₐ cache)⟩ := by
  refine (Continuation.zero hPA MacroCertificate.instruction_0 _ rfl).trans hPA ?_
  refine (ModelMacros.clear hPA MacroCertificate.instruction_2
    (fun top => bank 𝟘 top rank parameter cache 𝟘 𝟘 word)
    (fun _ => rfl) (fun _ _ => set_T ..) top).trans hPA ?_
  have counted := refill_loop hPA cache 𝟘 rank parameter word
  simp only [pa_zero_add hPA] at counted
  refine counted.trans hPA ?_
  simpa only [pa_zero_add hPA] using
    pair_stack hPA MacroCertificate.pair_10001 (S cache) rank parameter 𝟘 𝟘 𝟘 (word +ₐ cache)

end NFCS149.ModelWord
