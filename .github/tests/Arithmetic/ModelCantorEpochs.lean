module
import OTAxiomCheck
import OpenTuring.Search.Arithmetic.CantorEpochs
import OpenTuring.Arithmetic.Model.FinitePropagation

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.PA
assert_not_imported OpenTuring.Theory.NFU.FixedZF

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)

example {remainder : A → A} (defined : DefinableFun1 A remainder) (length : A) :
    ∃ cursor : A → A, DefinableFun1 A cursor ∧ cursor (zeroA A) = ofNatA A 2 ∧
      ∀ i, ltA A i length → cursor (succA A i) =
        addA A (addA A i (ofNatA A 3)) (remainder (cursor i)) :=
  OpenTuring.Search.Arithmetic.CantorEpochs.cursor_exists hPA defined length

example (a b n k : A)
    (first : betaA A a b (zeroA A) = ofNatA A 2)
    (step : ∀ i, ltA A i n → betaA A a b (succA A i) = addA A i (ofNatA A 3))
    (large : leA A (ofNatA A 3) k)
    (long : leA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) n) :
    betaA A a b
      (subA A (pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k)) (ofNatA A 2)) =
      pairC A (addA A k (ofNatA A 3)) (pairC A (zeroA A) k) := by
  apply OpenTuring.Search.Arithmetic.CantorEpochs.synchronize_beta hPA
    (remainder := fun _ => zeroA A) (fun _ => pa_zero_le hPA _) (fun _ _ => rfl)
    a b n k first _ large long
  intro i bound
  simpa only [(basicLaws_of_model hPA).add_zero] using step i bound

example {P : A → A → Prop} (defined : Definable2 A P) (a b n : A)
    (step : ∀ i, ltA A i n →
      P (succA A i) (betaA A a b (succA A i)) → P i (betaA A a b i))
    (last : P n (betaA A a b n)) : P (zeroA A) (betaA A a b (zeroA A)) :=
  FinitePropagation.backward_beta hPA defined a b n step last

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.Arithmetic.Model.IndexedIteration.exists_sequence,
  `OpenTuring.Arithmetic.Model.OrderedCarrier.definableInduction,
  `OpenTuring.Arithmetic.Model.OrderedCarrier.Cantor.double_tail_bound,
  `OpenTuring.Search.Arithmetic.CantorEpochs.Residual.synchronize,
  `OpenTuring.Search.Arithmetic.CantorEpochs.synchronize_beta,
  `OpenTuring.Search.Arithmetic.CantorEpochs.cursor_exists,
  `OpenTuring.Arithmetic.Model.FinitePropagation.backward_beta]
