module

public import NFCS149.ModelRowsSafety
public import OpenTuring.Arithmetic.Model.CantorStack.Extensions

/-! Exact internal stack lengths of the row generator, independently of proofs. -/

@[expose] public section
namespace NFCS149.ModelRows

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.CantorStack
open NFCS149.ModelPostfix

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pack_extension (values : List A) (tail : A) :
    Extension (ofNatA A values.length) (pack values tail) tail :=
  packListC_invariant (P := fun k w => Extension k w tail) values
    (extension_refl hPA tail) (fun x _ => extension_cons hPA x)

theorem pack_nonzero (values : List A) {tail : A} (nonzero : tail ≠ zeroA A) :
    pack values tail ≠ zeroA A :=
  extension_nonzero hPA nonzero (pack_extension hPA values tail)

theorem pair_nonzero (head : A) {tail : A} (nonzero : tail ≠ zeroA A) :
    pairC A head tail ≠ zeroA A :=
  pack_nonzero hPA [head] nonzero

/-- The final stack consists of exactly `7 * rank + 6` emitted values above
the saved top and exterior. The count itself ranges over the PA model. -/
theorem output_extension (parameter rank cache top stack : A) :
    Extension (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6))
      (output hPA parameter rank cache top stack) (pairC A top stack) := by
  have defined : Definable1 A (fun rank => ∀ cache top stack,
      Extension (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6))
        (output hPA parameter rank cache top stack) (pairC A top stack)) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    have out : FiniteDefinableFunction L_arith A (fun xs : Fin 4 → A =>
        output hPA parameter (xs 0) (xs 1) (xs 2) (xs 3)) :=
      (output_defined hPA).app (gs := ![fun _ => parameter, fun xs => xs 0,
        fun xs => xs 1, fun xs => xs 2, fun xs => xs 3])
        (Fin.cases (.const parameter) (Fin.cases (.proj 0) (Fin.cases (.proj 1)
          (Fin.cases (.proj 2) (Fin.cases (.proj 3) (fun i => i.elim0))))))
    exact extension_defined hPA
      (definable_add.app₂ (definable_mul.app₂ (.const (ofNatA A 7)) (.proj 0)) (.const (ofNatA A 6)))
      out ((pa_definableFun2_pairC hPA).app₂ (.proj 2) (.proj 3))
  refine Definable1.induction hPA defined ?_ ?_ rank cache top stack
  · intro cache top stack
    rw [output_zero hPA, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
    exact pack_extension hPA (six (zeroA A) parameter cache) (pairC A top stack)
  · intro rank ih cache top stack
    rw [output_successor hPA]
    have first := ih (succA A cache) (value .cantorian (succA A rank) parameter cache)
      (pack (six (succA A rank) parameter cache) (pairC A top stack))
    have second := extension_cons hPA (value .cantorian (succA A rank) parameter cache)
      (pack_extension hPA (six (succA A rank) parameter cache) (pairC A top stack))
    have same : addA A (addA A (mulA A (ofNatA A 7) rank) (ofNatA A 6)) (ofNatA A 7) =
        addA A (mulA A (ofNatA A 7) (succA A rank)) (ofNatA A 6) := by
      rw [(basicLaws_of_model hPA).mul_succ, pa_add_assoc hPA, pa_add_assoc hPA,
        pa_add_comm hPA (ofNatA A 6) (ofNatA A 7)]
    exact same ▸ extension_trans hPA first second

/-- Popping one of the generated rows still leaves an extension of the saved stack. -/
theorem output_tail_nonzero (parameter rank cache top stack : A)
    (nonzero : stack ≠ zeroA A) :
    sndC A (output hPA parameter rank cache top stack) ≠ zeroA A := by
  have ext := output_extension hPA parameter rank cache top stack
  rw [show ofNatA A 6 = succA A (ofNatA A 5) from rfl, (basicLaws_of_model hPA).add_succ] at ext
  exact extension_nonzero hPA (pair_nonzero hPA top nonzero) (extension_tail hPA ext)

end NFCS149.ModelRows
