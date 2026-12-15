module

public import NFCS149.ModelCompiler.Selection
public import NFCS149.ModelProofs

/-! Compile actual internally finite numerical proofs to uniform source words.
The command word is chosen before the incoming registers and exterior stack.
The internal proof length is unrestricted.
-/

@[expose] public section
namespace NFCS149.ModelCompiler

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.Calculus.BinaryImplication.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

def Builds (formula : A) : Prop :=
  ∀ tail, ∃ word, ∀ top parameter cache stack,
    stack ≠ zeroA A → Continues hPA (ready top parameter cache stack word)
      (ready formula (zeroA A) (zeroA A) (pairC A top stack) tail)

include hPA

theorem builds_defined : Definable1 A (Builds hPA) := by
  apply FiniteDefinable.all
  apply FiniteDefinable.ex
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.imp ((FiniteDefinableFunction.proj 6).eq (.const (zeroA A))).not
  exact continues_defined hPA
    (ready_defined hPA (.proj 3) (.proj 4) (.proj 5) (.proj 6) (.proj 2))
    (ready_defined hPA (.proj 0) (.const (zeroA A)) (.const (zeroA A))
      ((pa_definableFun2_pairC hPA).app₂ (.proj 3) (.proj 6)) (.proj 1))

theorem builds_zero : Builds hPA (zeroA A) := reset hPA

theorem builds_row (row : Calculus.Row) (rank parameter cache : A)
    (guard : ModelProofs.Admissible row rank cache) :
    Builds hPA (ModelSyntax.value row rank parameter cache) := by
  rcases pa_cases hPA cache with rfl | ⟨offset, rfl⟩
  · exact (pa_not_lt_zero hPA _ guard.1).elim
  have clockEq : addA A (ofNatA A 1) offset = succA A offset := by
    rw [show ofNatA A 1 = succA A (zeroA A) from rfl,
      pa_succ_add hPA, pa_zero_add hPA]
  obtain ⟨before, after, select⟩ := ModelRows.select_row hPA row rank parameter guard.2 offset
  intro tail
  obtain ⟨dropWord, discard⟩ := drops hPA after (popWord (zeroA A) (popWord (zeroA A) tail))
  obtain ⟨promoteWord, promoteRun⟩ := promote hPA
    (ModelSyntax.value row rank parameter (succA A offset)) dropWord
  obtain ⟨selectWord, selectRun⟩ := shifts hPA before promoteWord
  obtain ⟨word, resetRun⟩ := reset hPA (emitWord (addA A rank offset) parameter selectWord)
  refine ⟨word, fun top incomingParameter incomingCache stack nonzero => ?_⟩
  have baseNe := ModelRows.pair_nonzero hPA top nonzero
  have savedNe := ModelRows.pair_nonzero hPA (zeroA A) baseNe
  have headerNe := ModelRows.pair_nonzero hPA (imp (zeroA A) (zeroA A)) savedNe
  obtain ⟨suffix, selected, restored⟩ := select (ofNatA A 1)
    (imp (zeroA A) (zeroA A)) (pairC A (zeroA A) (pairC A top stack))
  rw [clockEq] at selected
  have suffixNe := extension_nonzero hPA headerNe restored
  apply (resetRun top incomingParameter incomingCache stack nonzero).trans hPA
  have emitRun := emit hPA (zeroA A) (zeroA A) (zeroA A) (pairC A top stack)
    (addA A rank offset) parameter selectWord baseNe
  simp only [pa_zero_add hPA] at emitRun
  apply emitRun.trans hPA
  apply (selectRun (zeroA A) _ _ _ suffix suffixNe (by
    simpa only [pa_pairC_unpairC hPA, pa_ofNat_succ, pa_ofNat_zero,
      ModelCalculus.header] using selected)).trans hPA
  apply (promoteRun (zeroA A) (zeroA A) suffix suffixNe).trans hPA
  obtain ⟨lastCache, discardRun⟩ := discard
    (ModelSyntax.value row rank parameter (succA A offset)) (zeroA A) suffix
    (pairC A (imp (zeroA A) (zeroA A)) (pairC A (zeroA A) (pairC A top stack)))
    headerNe restored
  apply discardRun.trans hPA
  have firstPop := pop hPA (ModelSyntax.value row rank parameter (succA A offset))
    (zeroA A) lastCache
    (pairC A (imp (zeroA A) (zeroA A)) (pairC A (zeroA A) (pairC A top stack)))
    (zeroA A) (popWord (zeroA A) tail)
    (by simpa only [pa_sndC_pairC hPA] using savedNe)
  simp only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero] at firstPop
  apply firstPop.trans hPA
  simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero] using
    pop hPA (ModelSyntax.value row rank parameter (succA A offset)) (zeroA A)
      (imp (zeroA A) (zeroA A)) (pairC A (zeroA A) (pairC A top stack))
      (zeroA A) tail (by simpa only [pa_sndC_pairC hPA] using baseNe)

theorem builds_mp {premise conclusion : A}
    (major : Builds hPA (imp premise conclusion)) (minor : Builds hPA premise) :
    Builds hPA conclusion := by
  intro tail
  obtain ⟨minorWord, minorRun⟩ := minor (popWord (zeroA A) (compareWord conclusion tail))
  obtain ⟨majorWord, majorRun⟩ := major minorWord
  obtain ⟨word, resetRun⟩ := reset hPA majorWord
  refine ⟨word, fun top parameter cache stack nonzero => ?_⟩
  have baseNe := ModelRows.pair_nonzero hPA top nonzero
  have savedNe := ModelRows.pair_nonzero hPA (zeroA A) baseNe
  apply (resetRun top parameter cache stack nonzero).trans hPA
  apply (majorRun (zeroA A) (zeroA A) (zeroA A) (pairC A top stack) baseNe).trans hPA
  apply (minorRun (imp premise conclusion) (zeroA A) (zeroA A)
    (pairC A (zeroA A) (pairC A top stack)) savedNe).trans hPA
  have popRun := pop hPA premise (zeroA A) (zeroA A)
    (pairC A (imp premise conclusion) (pairC A (zeroA A) (pairC A top stack)))
    (zeroA A) (compareWord conclusion tail)
    (by simpa only [pa_sndC_pairC hPA] using savedNe)
  simp only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero] at popRun
  apply popRun.trans hPA
  simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, pa_zero_add hPA, ite_true] using
    compare hPA premise (zeroA A) (imp premise conclusion)
      (pairC A (zeroA A) (pairC A top stack)) conclusion tail
      (by simpa only [pa_sndC_pairC hPA] using baseNe)

/-- Elimination of the independent beta-coded proof predicate compiles every
proof line, including proofs with nonstandard internal length. -/
theorem builds_of_generated {formula : A} (proof : ModelProofs.Generated formula) :
    Builds hPA formula := by
  apply OpenTuring.Calculus.Detachment.Model.eliminate hPA (builds_defined hPA) ?_
    (builds_mp hPA) proof
  rintro formula (rfl | ⟨row, _, rank, parameter, cache, guard, rfl⟩)
  · exact builds_zero hPA
  · exact builds_row hPA row rank parameter cache guard

/-- A numerical proof of the alarm produces a single word which works from
every incoming register state with a nonempty stack. -/
theorem halting_word (proof : ModelProofs.Generated (ofNatA A 2)) :
    ∃ word, ∀ top parameter cache stack,
      stack ≠ zeroA A → Halts hPA (ready top parameter cache stack word) := by
  obtain ⟨promoteWord, promoteRun⟩ := promote hPA (zeroA A) (popWord (zeroA A) (zeroA A))
  obtain ⟨word, compile⟩ := builds_of_generated hPA proof promoteWord
  refine ⟨word, fun top parameter cache stack nonzero => ?_⟩
  apply compile top parameter cache stack nonzero
  apply promoteRun (ofNatA A 2) (zeroA A) (pairC A top stack)
    (ModelRows.pair_nonzero hPA top nonzero)
  exact alarm hPA (zeroA A) (zeroA A) (pairC A top stack) (zeroA A)

end NFCS149.ModelCompiler
