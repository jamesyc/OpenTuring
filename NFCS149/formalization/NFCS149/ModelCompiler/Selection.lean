module

public import NFCS149.ModelCompiler.Stack
public import NFCS149.ModelRowsSelection

/-! Command compilation for internal offsets in the generated row stack. -/

@[expose] public section
namespace NFCS149.ModelCompiler

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open OpenTuring.Calculus.BinaryImplication.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

/-- Shift an internally finite prefix of the cache-and-stack pair. -/
def Shifts (length : A) : Prop :=
  ∀ tail, ∃ word, ∀ top cache stack target suffix,
    suffix ≠ zeroA A →
    Extension length (pairC A cache stack) (pairC A target suffix) →
    Continues hPA (ready top (zeroA A) cache stack word)
      (ready top (zeroA A) target suffix tail)

include hPA

theorem shifts_defined : Definable1 A (Shifts hPA) := by
  apply FiniteDefinable.all
  apply FiniteDefinable.ex
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.all
  apply FiniteDefinable.imp ((FiniteDefinableFunction.proj 7).eq (.const (zeroA A))).not
  apply FiniteDefinable.imp (extension_defined hPA (.proj 0)
    ((pa_definableFun2_pairC hPA).app₂ (.proj 4) (.proj 5))
    ((pa_definableFun2_pairC hPA).app₂ (.proj 6) (.proj 7)))
  exact continues_defined hPA
    (ready_defined hPA (.proj 3) (.const (zeroA A)) (.proj 4) (.proj 5) (.proj 2))
    (ready_defined hPA (.proj 3) (.const (zeroA A)) (.proj 6) (.proj 7) (.proj 1))

theorem shifts (length : A) : Shifts hPA length := by
  refine Definable1.induction hPA (shifts_defined hPA) ?_ ?_ length
  · intro tail
    refine ⟨tail, fun top cache stack target suffix _ extended => ?_⟩
    have same := (Iteration.zero_iff hPA).mp extended
    have cacheEq := congrArg (fstC A) same
    have stackEq := congrArg (sndC A) same
    simp only [pa_fstC_pairC hPA] at cacheEq
    simp only [pa_sndC_pairC hPA] at stackEq
    subst target
    subst suffix
    exact Continues.refl hPA _
  · intro length ih tail
    obtain ⟨word, run⟩ := ih (popWord (zeroA A) tail)
    refine ⟨word, fun top cache stack target suffix nonzero extended => ?_⟩
    obtain ⟨middle, before, after⟩ := extension_last hPA extended
    have middleTail : sndC A middle ≠ zeroA A := by
      rw [after]
      exact ModelRows.pair_nonzero hPA target nonzero
    have before' : Extension length (pairC A cache stack)
        (pairC A (fstC A middle) (sndC A middle)) := by
      simpa only [pa_pairC_unpairC hPA] using before
    apply (run top cache stack (fstC A middle) (sndC A middle) middleTail before').trans hPA
    have last := pop hPA top (zeroA A) (fstC A middle) (sndC A middle)
      (zeroA A) tail (by simpa only [after, pa_sndC_pairC hPA] using nonzero)
    simpa only [after, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
      (basicLaws_of_model hPA).add_zero] using last

end NFCS149.ModelCompiler
