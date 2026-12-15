module

public import NFCS149.ModelPostfix
public import NFCS149.MacroCertificate
public import OpenTuring.Arithmetic.Model.Iteration

/-! Exact internally coded execution of the rank loop.

The source iteration records the rank, clock, top, and packed exterior. Its
length is the input rank inside the PA model. The seven row values are those
computed by the literal postfix certificates.
-/

@[expose] public section
namespace NFCS149.ModelRows

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros
open OpenTuring.Arithmetic.Model.Iteration
open NFCS149.RegisterProgram NFCS149.ModelRegisterMacros NFCS149.ModelPostfix
open NFCS149.RegisterMacros (label)

variable {A : Type} [L_arith.Structure A]

/-- Arithmetic coding of the live source fields between successive batches. -/
noncomputable def stateCode (rank cache top stack : A) : A :=
  pairC A rank (pairC A cache (pairC A top stack))

/-- One positive-rank batch, including the decremented rank and incremented clock. -/
noncomputable def next (parameter code : A) : A :=
  let rank := fstC A code
  let cache := fstC A (sndC A code)
  let top := fstC A (sndC A (sndC A code))
  let stack := sndC A (sndC A (sndC A code))
  stateCode (subA A rank (ofNatA A 1)) (succA A cache)
    (value .cantorian rank parameter cache)
    (pack (six rank parameter cache) (pairC A top stack))

/-- Exact source generation, retaining the final rank-zero six-row batch. -/
noncomputable def Generated (parameter rank cache top stack output : A) : Prop :=
  ∃ lastTop lastStack,
    Iterates (next parameter) rank (stateCode rank cache top stack)
      (stateCode (zeroA A) (addA A cache rank) lastTop lastStack) ∧
    output = pack (six (zeroA A) parameter (addA A cache rank))
      (pairC A lastTop lastStack)

variable (hPA : A ⊨ PA)
include hPA

theorem stateCode_defined {n : Nat} {rank cache top stack : (Fin n → A) → A}
    (dr : FiniteDefinableFunction L_arith A rank)
    (dc : FiniteDefinableFunction L_arith A cache)
    (dt : FiniteDefinableFunction L_arith A top)
    (ds : FiniteDefinableFunction L_arith A stack) :
    FiniteDefinableFunction L_arith A
      (fun xs => stateCode (rank xs) (cache xs) (top xs) (stack xs)) :=
  (pa_definableFun2_pairC hPA).app₂ dr
    ((pa_definableFun2_pairC hPA).app₂ dc ((pa_definableFun2_pairC hPA).app₂ dt ds))

theorem next_defined (parameter : A) : DefinableFun1 A (next parameter) := by
  have dr := pa_definableFun1_fstC hPA
  have tail := pa_definableFun1_sndC hPA
  have dc := FiniteDefinableFunction.comp dr tail
  have dt := FiniteDefinableFunction.comp dr (FiniteDefinableFunction.comp tail tail)
  have ds := FiniteDefinableFunction.comp tail
    (FiniteDefinableFunction.comp tail tail)
  exact stateCode_defined hPA
    ((pa_definableFun2_sub hPA).app₂ dr (.const _))
    (FiniteDefinableFunction.comp definable_succ dc)
    (value_defined hPA .cantorian dr (.const parameter) dc)
    (six_pack_defined hPA dr (.const parameter) dc ((pa_definableFun2_pairC hPA).app₂ dt ds))

theorem next_defined_uniform : DefinableFun2 A next := by
  have dr := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA)
    (FiniteDefinableFunction.proj (1 : Fin 2))
  have tail := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA)
    (FiniteDefinableFunction.proj (1 : Fin 2))
  have dc := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) tail
  have inner := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) tail
  have dt := FiniteDefinableFunction.comp (pa_definableFun1_fstC hPA) inner
  have ds := FiniteDefinableFunction.comp (pa_definableFun1_sndC hPA) inner
  exact stateCode_defined hPA
    ((pa_definableFun2_sub hPA).app₂ dr (.const _))
    (FiniteDefinableFunction.comp definable_succ dc)
    (value_defined hPA .cantorian dr (.proj 0) dc)
    (six_pack_defined hPA dr (.proj 0) dc ((pa_definableFun2_pairC hPA).app₂ dt ds))

theorem generated_defined {n : Nat}
    {parameter rank cache top stack output : (Fin n → A) → A}
    (dp : FiniteDefinableFunction L_arith A parameter)
    (dr : FiniteDefinableFunction L_arith A rank)
    (dc : FiniteDefinableFunction L_arith A cache)
    (dt : FiniteDefinableFunction L_arith A top)
    (ds : FiniteDefinableFunction L_arith A stack)
    (dout : FiniteDefinableFunction L_arith A output) :
    FiniteDefinable L_arith A (fun xs =>
      Generated (parameter xs) (rank xs) (cache xs) (top xs) (stack xs) (output xs)) := by
  have core : FiniteDefinable L_arith A (fun xs : Fin 6 → A =>
      Generated (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
    apply FiniteDefinable.ex (R := fun (xs : Fin 6 → A) lastTop => ∃ lastStack,
      Iterates (next (xs 0)) (xs 1) (stateCode (xs 1) (xs 2) (xs 3) (xs 4))
        (stateCode (zeroA A) (addA A (xs 2) (xs 1)) lastTop lastStack) ∧
      xs 5 = pack (six (zeroA A) (xs 0) (addA A (xs 2) (xs 1))) (pairC A lastTop lastStack))
    apply FiniteDefinable.ex
    apply FiniteDefinable.and
    · exact Iteration.defined_parameter hPA (next_defined_uniform hPA) (.proj 0) (.proj 1)
        (stateCode_defined hPA (.proj 1) (.proj 2) (.proj 3) (.proj 4))
        (stateCode_defined hPA (.const _) (definable_add.app₂ (.proj 2) (.proj 1))
          (.proj 6) (.proj 7))
    · exact (FiniteDefinableFunction.proj 5).eq
        (six_pack_defined hPA (.const _) (.proj 0) (definable_add.app₂ (.proj 2) (.proj 1))
          ((pa_definableFun2_pairC hPA).app₂ (.proj 6) (.proj 7)))
  exact core.app (fs := ![parameter, rank, cache, top, stack, output])
    (Fin.cases dp (Fin.cases dr (Fin.cases dc (Fin.cases dt (Fin.cases ds
      (Fin.cases dout (fun i => i.elim0)))))))

theorem next_successor (rank cache top parameter stack : A) :
    next parameter (stateCode (succA A rank) cache top stack) =
      stateCode rank (succA A cache) (value .cantorian (succA A rank) parameter cache)
        (pack (six (succA A rank) parameter cache) (pairC A top stack)) := by
  simp only [next, stateCode, pa_fstC_pairC hPA, pa_sndC_pairC hPA, pa_sub_succ_one hPA]

/-- The actual positive-rank loop edge matches the source iteration exactly. -/
theorem positive_batch (rank cache top parameter stack word : A) :
    Continuation program
      ⟨label 30000, bank (zeroA A) top (succA A rank) parameter cache (zeroA A) stack word⟩
      ⟨label 30000, bank (zeroA A) (value .cantorian (succA A rank) parameter cache)
        rank parameter (succA A cache) (zeroA A)
        (pack (six (succA A rank) parameter cache) (pairC A top stack)) word⟩ := by
  refine (batch_continuation hPA top (succA A rank) parameter cache stack word).trans hPA ?_
  refine (Continuation.dec hPA MacroCertificate.instruction_3000 _ rank rfl).trans hPA ?_
  rw [set_R]
  have edge := Continuation.inc hPA MacroCertificate.instruction_1800
    (bank (zeroA A) (value .cantorian (succA A rank) parameter cache) rank parameter cache
      (zeroA A) (pack (six (succA A rank) parameter cache) (pairC A top stack)) word)
  have read : bank (zeroA A) (value .cantorian (succA A rank) parameter cache) rank parameter cache
      (zeroA A) (pack (six (succA A rank) parameter cache) (pairC A top stack)) word 4 = cache := rfl
  rwa [read, set_C] at edge

/-- The complete positive-rank prefix has exactly the source-coded sequence
of batches, even when the input rank is nonstandard. -/
theorem positive_loop (rank cache top parameter stack word : A) :
    ∃ lastTop lastStack,
      Iterates (next parameter) rank (stateCode rank cache top stack)
        (stateCode (zeroA A) (addA A cache rank) lastTop lastStack) ∧
      Continuation program
        ⟨label 30000, bank (zeroA A) top rank parameter cache (zeroA A) stack word⟩
        ⟨label 30000, bank (zeroA A) lastTop (zeroA A) parameter
          (addA A cache rank) (zeroA A) lastStack word⟩ := by
  have defined : Definable1 A (fun rank => ∀ cache top stack, ∃ lastTop lastStack,
      Iterates (next parameter) rank (stateCode rank cache top stack)
        (stateCode (zeroA A) (addA A cache rank) lastTop lastStack) ∧
      Continuation program
        ⟨label 30000, bank (zeroA A) top rank parameter cache (zeroA A) stack word⟩
        ⟨label 30000, bank (zeroA A) lastTop (zeroA A) parameter
          (addA A cache rank) (zeroA A) lastStack word⟩) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    apply FiniteDefinable.and
    · exact Iteration.defined hPA (next_defined hPA parameter) (.proj 0)
        (stateCode_defined hPA (.proj 0) (.proj 1) (.proj 2) (.proj 3))
        (stateCode_defined hPA (.const _) (definable_add.app₂ (.proj 1) (.proj 0))
          (.proj 4) (.proj 5))
    · exact Continuation.defined hPA (label 30000) (label 30000) _ _
        (bank_defined (.const _) (.proj 2) (.proj 0) (.const parameter) (.proj 1)
          (.const _) (.proj 3) (.const word))
        (bank_defined (.const _) (.proj 4) (.const _) (.const parameter)
          (definable_add.app₂ (.proj 1) (.proj 0)) (.const _) (.proj 5) (.const word))
  refine Definable1.induction hPA defined ?_ ?_ rank cache top stack
  · intro cache top stack
    refine ⟨top, stack, ?_, ?_⟩
    · simpa only [(basicLaws_of_model hPA).add_zero] using
        Iteration.zero (f := next parameter) hPA (stateCode (zeroA A) cache top stack)
    · simpa only [(basicLaws_of_model hPA).add_zero] using
        (Continuation.refl (program := program) hPA
          ⟨label 30000, bank (zeroA A) top (zeroA A) parameter cache (zeroA A) stack word⟩)
  · intro rank ih cache top stack
    obtain ⟨lastTop, lastStack, source, run⟩ := ih (succA A cache)
      (value .cantorian (succA A rank) parameter cache)
      (pack (six (succA A rank) parameter cache) (pairC A top stack))
    have sum : addA A (succA A cache) rank = addA A cache (succA A rank) := by
      rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
    rw [sum] at source run
    refine ⟨lastTop, lastStack, ?_, (positive_batch hPA rank cache top parameter stack word).trans hPA run⟩
    have first : Iterates (next parameter) (ofNatA A 1)
        (stateCode (succA A rank) cache top stack)
        (stateCode rank (succA A cache) (value .cantorian (succA A rank) parameter cache)
          (pack (six (succA A rank) parameter cache) (pairC A top stack))) :=
      OpenTuring.Arithmetic.BetaTraces.single hPA (next_successor hPA ..).symm
    simpa only [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA] using
      Iteration.trans hPA first source

/-- Actual full generator calibration in every PA model, with exact internally
coded source generation and both directions of subsequent halting. -/
theorem batch_loop (rank cache top parameter stack word : A) :
    ∃ output, Generated parameter rank cache top stack output ∧
      Continuation program
        ⟨label 30000, bank (zeroA A) top rank parameter cache (zeroA A) stack word⟩
        ⟨label 1909, bank (zeroA A) (value .cantorian (zeroA A) parameter (addA A cache rank))
          (zeroA A) parameter (addA A cache rank) (zeroA A) output word⟩ := by
  obtain ⟨lastTop, lastStack, source, run⟩ := positive_loop hPA rank cache top parameter stack word
  refine ⟨pack (six (zeroA A) parameter (addA A cache rank)) (pairC A lastTop lastStack),
    ⟨lastTop, lastStack, source, rfl⟩, run.trans hPA ?_⟩
  refine (batch_continuation hPA lastTop (zeroA A) parameter (addA A cache rank) lastStack word).trans hPA ?_
  exact Continuation.zero hPA MacroCertificate.instruction_3000 _ rfl

theorem generated_unique {parameter rank cache top stack first last : A}
    (before : Generated parameter rank cache top stack first)
    (after : Generated parameter rank cache top stack last) : first = last := by
  obtain ⟨firstTop, firstStack, firstRun, firstOutput⟩ := before
  obtain ⟨lastTop, lastStack, lastRun, lastOutput⟩ := after
  have finalState := Iteration.unique hPA firstRun lastRun
  have topEq := congrArg (fun code => fstC A (sndC A (sndC A code))) finalState
  have stackEq := congrArg (fun code => sndC A (sndC A (sndC A code))) finalState
  simp only [stateCode, pa_fstC_pairC hPA, pa_sndC_pairC hPA] at topEq stackEq
  rw [firstOutput, lastOutput, topEq, stackEq]

theorem generated_total (parameter rank cache top stack : A) :
    ∃ output, Generated parameter rank cache top stack output := by
  obtain ⟨output, generated, _⟩ := batch_loop hPA rank cache top parameter stack (zeroA A)
  exact ⟨output, generated⟩

/-- The uniquely specified source generator, with a definable arithmetic graph. -/
noncomputable def output (parameter rank cache top stack : A) : A :=
  Classical.choose (generated_total hPA parameter rank cache top stack)

theorem output_spec (parameter rank cache top stack : A) :
    Generated parameter rank cache top stack (output hPA parameter rank cache top stack) :=
  Classical.choose_spec (generated_total hPA parameter rank cache top stack)

theorem output_iff (parameter rank cache top stack result : A) :
    output hPA parameter rank cache top stack = result ↔
      Generated parameter rank cache top stack result := by
  constructor
  · rintro rfl
    exact output_spec hPA parameter rank cache top stack
  · exact generated_unique hPA (output_spec hPA parameter rank cache top stack)

theorem output_defined : FiniteDefinableFunction L_arith A
    (fun xs : Fin 5 → A => output hPA (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  apply FiniteDefinable.equiv (fun xs => output_iff hPA (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5))
  exact generated_defined hPA (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5)

end NFCS149.ModelRows
