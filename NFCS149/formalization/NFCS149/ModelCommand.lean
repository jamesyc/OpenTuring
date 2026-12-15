module

public import NFCS149.ModelWord
public import NFCS149.ModelRows
public import NFCS149.ModelCalculus

/-! Exact decoded-command contracts for arbitrary PA-model codes.
The source stack is an arithmetic code, and an emission carries the internally
finite source-generation relation from ModelRows. These are actual program
runs; none is a calibration assumption.
-/

@[expose] public section
namespace NFCS149.ModelCommand

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros NFCS149.ModelWord
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
local notation "𝟘" => zeroA A
local notation "S" => succA A
local infixl:65 " +ₐ " => addA A

theorem emit_to_pop (top parameter cache rank stack word : A) :
    ∃ output,
      ModelRows.Generated parameter rank (S cache) (ModelCalculus.header cache)
        (pairC A top stack) output ∧
      Continuation program ⟨label 2000, bank 𝟘 top rank parameter cache 𝟘 stack word⟩
        ⟨label 1978, bank 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 output word⟩ := by
  obtain ⟨output, generated, loop⟩ := ModelRows.batch_loop hPA rank (S cache)
    (ModelCalculus.header cache) parameter (pairC A top stack) word
  refine ⟨output, generated, ?_⟩
  refine (push_zero hPA MacroCertificate.push_2000 top rank parameter cache stack word).trans hPA ?_
  refine (push_c hPA MacroCertificate.push_2011 𝟘 rank parameter cache (pairC A top stack) word).trans hPA ?_
  refine (star hPA MacroCertificate.star_2027 cache rank parameter cache 𝟘
    (pairC A top stack) word).trans hPA ?_
  refine (Continuation.inc hPA MacroCertificate.instruction_2045 _).trans hPA ?_
  have readT : bank 𝟘 (doubledPair cache 𝟘) rank parameter cache 𝟘 (pairC A top stack) word 1 =
      doubledPair cache 𝟘 := rfl
  rw [readT, set_T]
  refine (Continuation.inc hPA MacroCertificate.instruction_1800 _).trans hPA ?_
  have readC : bank 𝟘 (S (doubledPair cache 𝟘)) rank parameter cache 𝟘 (pairC A top stack) word 4 = cache := rfl
  rw [readC, set_C]
  refine loop.trans hPA ?_
  have finish := ModelCompare.compare hPA
    (ModelPostfix.value .cantorian 𝟘 parameter ((S cache) +ₐ rank)) parameter
    ((S cache) +ₐ rank) output word
  simpa only [ite_eq_right (ModelCalculus.last_row_comparison_misses hPA parameter ((S cache) +ₐ rank))] using finish

/-- A pop observes the incoming cache before changing it. -/
theorem pop (top parameter cache stack immediate word : A) (safe : cache ≠ ofNatA A 2) :
    Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack
      (pairC A 𝟘 (pairC A immediate word))⟩
      ⟨label 0, bank 𝟘 top 𝟘 (parameter +ₐ immediate) (fstC A stack) 𝟘 (sndC A stack) word⟩ := by
  refine (fields hPA top parameter cache stack 𝟘 immediate word).trans hPA ?_
  refine (Continuation.zero hPA MacroCertificate.instruction_28 _ rfl).trans hPA ?_
  refine (safe_alarm hPA top 𝟘 (parameter +ₐ immediate) cache stack word safe).trans hPA ?_
  have popped := pop_cache hPA top 𝟘 (parameter +ₐ immediate) (fstC A stack) (sndC A stack) word
  rwa [pa_pairC_unpairC hPA] at popped

open Classical in
theorem compare (top parameter cache stack immediate word : A) :
    Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack
      (pairC A (ofNatA A 1) (pairC A immediate word))⟩
      ⟨label 0, bank 𝟘
        (if cache = ModelCompare.implication top (parameter +ₐ immediate) then parameter +ₐ immediate else 𝟘)
        𝟘 𝟘 (fstC A stack) 𝟘 (sndC A stack) word⟩ := by
  refine (fields hPA top parameter cache stack (ofNatA A 1) immediate word).trans hPA ?_
  refine (Continuation.dec hPA MacroCertificate.instruction_28 _ 𝟘 rfl).trans hPA ?_
  rw [set_R]
  refine (Continuation.zero hPA MacroCertificate.instruction_29 _ rfl).trans hPA ?_
  refine (ModelCompare.compare hPA top (parameter +ₐ immediate) cache stack word).trans hPA ?_
  have popped := pop_cache hPA
    (if cache = ModelCompare.implication top (parameter +ₐ immediate) then parameter +ₐ immediate else 𝟘)
    𝟘 𝟘 (fstC A stack) (sndC A stack) word
  rwa [pa_pairC_unpairC hPA] at popped

theorem emit (top parameter cache stack immediate rank word : A) :
    ∃ output,
      ModelRows.Generated (parameter +ₐ immediate) rank (S cache) (ModelCalculus.header cache)
        (pairC A top stack) output ∧
      Continuation program ⟨label 8, bank 𝟘 top 𝟘 parameter cache 𝟘 stack
        (pairC A (S (S rank)) (pairC A immediate word))⟩
        ⟨label 0, bank 𝟘 𝟘 𝟘 𝟘 (fstC A output) 𝟘 (sndC A output) word⟩ := by
  obtain ⟨output, generated, generation⟩ := emit_to_pop hPA top (parameter +ₐ immediate) cache rank stack word
  refine ⟨output, generated, ?_⟩
  refine (fields hPA top parameter cache stack (S (S rank)) immediate word).trans hPA ?_
  refine (Continuation.dec hPA MacroCertificate.instruction_28 _ (S rank) rfl).trans hPA ?_
  rw [set_R]
  refine (Continuation.dec hPA MacroCertificate.instruction_29 _ rank rfl).trans hPA ?_
  rw [set_R]
  refine generation.trans hPA ?_
  have popped := pop_cache hPA 𝟘 𝟘 𝟘 (fstC A output) (sndC A output) word
  rwa [pa_pairC_unpairC hPA] at popped

theorem pop_halts (top parameter stack immediate word : A) :
    ArithRMHalts A program ⟨label 8, bank 𝟘 top 𝟘 parameter (ofNatA A 2) 𝟘 stack
      (pairC A 𝟘 (pairC A immediate word))⟩ := by
  apply (fields hPA top parameter (ofNatA A 2) stack 𝟘 immediate word).mpr
  apply (Continuation.zero hPA MacroCertificate.instruction_28 _ rfl).mpr
  exact alarm_halts hPA top 𝟘 (parameter +ₐ immediate) stack word

end NFCS149.ModelCommand
