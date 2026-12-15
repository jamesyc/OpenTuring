module

public import NFCS149.ModelCompiler.Continuations

/-! Internally many pop commands, followed by reset and promotion macros. -/

@[expose] public section
namespace NFCS149.ModelCompiler

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.Calculus.BinaryImplication.Model
open NFCS149.ModelPostfix

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

def Drops (length : A) : Prop :=
  ∀ tail, ∃ word, ∀ top cache front suffix, suffix ≠ zeroA A → Extension length front suffix →
    ∃ lastCache, Continues hPA (ready top (zeroA A) cache front word)
      (ready top (zeroA A) lastCache suffix tail)

include hPA

theorem drops_defined : Definable1 A (Drops hPA) := by
  apply FiniteDefinable.all
  apply FiniteDefinable.ex
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.imp ((FiniteDefinableFunction.proj 6).eq (.const (zeroA A))).not
  apply FiniteDefinable.imp (extension_defined hPA (.proj 0) (.proj 5) (.proj 6))
  apply FiniteDefinable.ex
  exact continues_defined hPA
    (ready_defined hPA (.proj 3) (.const (zeroA A)) (.proj 4) (.proj 5) (.proj 2))
    (ready_defined hPA (.proj 3) (.const (zeroA A)) (.proj 7) (.proj 6) (.proj 1))

theorem drops (length : A) : Drops hPA length := by
  refine Definable1.induction hPA (drops_defined hPA) ?_ ?_ length
  · intro tail
    refine ⟨tail, fun top cache front suffix _ extended => ?_⟩
    have same := (Iteration.zero_iff hPA).mp extended
    subst suffix
    exact ⟨cache, Continues.refl hPA _⟩
  · intro length ih tail
    obtain ⟨word, run⟩ := ih (popWord (zeroA A) tail)
    refine ⟨word, fun top cache front suffix nonzero extended => ?_⟩
    obtain ⟨middle, before, after⟩ := extension_last hPA extended
    have middleNe : middle ≠ zeroA A := by
      intro empty
      rw [empty, pa_sndC_zero hPA] at after
      exact nonzero after.symm
    obtain ⟨middleCache, first⟩ := run top cache front middle middleNe before
    refine ⟨fstC A middle, first.trans hPA ?_⟩
    have last := pop hPA top (zeroA A) middleCache middle (zeroA A) tail (after ▸ nonzero)
    simpa only [(basicLaws_of_model hPA).add_zero, after] using last

theorem retrieve (length tail : A) : ∃ word, ∀ top cache front value suffix,
    suffix ≠ zeroA A → Extension length front (pairC A value suffix) →
    Continues hPA (ready top (zeroA A) cache front word)
      (ready top (zeroA A) value suffix tail) := by
  obtain ⟨word, run⟩ := drops hPA length (popWord (zeroA A) tail)
  refine ⟨word, fun top cache front value suffix nonzero extended => ?_⟩
  obtain ⟨middleCache, first⟩ := run top cache front (pairC A value suffix)
    (ModelRows.pair_nonzero hPA value nonzero) extended
  apply first.trans hPA
  simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero] using
    pop hPA top (zeroA A) middleCache (pairC A value suffix) (zeroA A) tail
      (by simpa only [pa_sndC_pairC hPA] using nonzero)

/-- One zero-rank generation and six pops save the old top and expose the
header of the incoming cache, uniformly over all incoming arithmetic data. -/
theorem sweep (tail : A) : ∃ word, ∀ top parameter cache stack,
    stack ≠ zeroA A → Continues hPA (ready top parameter cache stack word)
      (ready (zeroA A) (zeroA A) (imp (zeroA A) cache) (pairC A top stack) tail) := by
  obtain ⟨discardWord, discard⟩ := retrieve hPA (ofNatA A 5) tail
  refine ⟨emitWord (zeroA A) (zeroA A) discardWord,
    fun top parameter cache stack nonzero => ?_⟩
  have extended : Extension (ofNatA A 5)
      (sndC A (pack (six (zeroA A) parameter (succA A cache))
        (pairC A (ModelCalculus.header cache) (pairC A top stack))))
      (pairC A (ModelCalculus.header cache) (pairC A top stack)) := by
    simp only [six, List.map_cons, List.map_nil, pack, packListC, List.foldr_cons, pa_sndC_pairC hPA]
    simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, pack, packListC, List.foldr_cons] using
      ModelRows.pack_extension hPA
      ([.composition, .congruence, .extensional, .tester, .konst].map
        (fun row => value row (zeroA A) parameter (succA A cache)))
      (pairC A (ModelCalculus.header cache) (pairC A top stack))
  have first := emit hPA top parameter cache stack (zeroA A) (zeroA A) discardWord nonzero
  simp only [(basicLaws_of_model hPA).add_zero, ModelRows.output_zero hPA] at first
  exact first.trans hPA (discard (zeroA A) _ _ (ModelCalculus.header cache)
    (pairC A top stack) (ModelRows.pair_nonzero hPA top nonzero) extended)

/-- Reset preserves an arbitrary nonempty exterior and saves the incoming top. -/
theorem reset (tail : A) : ∃ word, ∀ top parameter cache stack,
    stack ≠ zeroA A → Continues hPA (ready top parameter cache stack word)
      (ready (zeroA A) (zeroA A) (zeroA A) (pairC A top stack) tail) := by
  obtain ⟨secondWord, second⟩ := sweep hPA (compareWord (zeroA A) tail)
  obtain ⟨firstWord, first⟩ := sweep hPA secondWord
  refine ⟨firstWord, fun top parameter cache stack nonzero => ?_⟩
  apply (first top parameter cache stack nonzero).trans hPA
  apply (second (zeroA A) (zeroA A) (imp (zeroA A) cache) (pairC A top stack)
    (ModelRows.pair_nonzero hPA top nonzero)).trans hPA
  simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, (basicLaws_of_model hPA).add_zero,
    ite_self] using compare hPA (zeroA A) (zeroA A)
      (imp (zeroA A) (imp (zeroA A) cache)) (pairC A (zeroA A) (pairC A top stack))
      (zeroA A) tail (by
        simpa only [pa_sndC_pairC hPA] using ModelRows.pair_nonzero hPA top nonzero)

theorem promote (value tail : A) : ∃ word, ∀ top parameter stack,
    stack ≠ zeroA A → Continues hPA (ready top parameter value stack word)
      (ready value (zeroA A) top stack tail) := by
  obtain ⟨word, run⟩ := sweep hPA (compareWord value tail)
  refine ⟨word, fun top parameter stack nonzero => ?_⟩
  apply (run top parameter value stack nonzero).trans hPA
  simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA, pa_zero_add hPA, ite_true] using
    compare hPA (zeroA A) (zeroA A) (imp (zeroA A) value) (pairC A top stack) value tail
      (by simpa only [pa_sndC_pairC hPA] using nonzero)

end NFCS149.ModelCompiler
