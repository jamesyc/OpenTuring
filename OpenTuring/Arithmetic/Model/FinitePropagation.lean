module
public import OpenTuring.Arithmetic.Model.Curried

/-! Backward propagation along an internally finite arithmetic sequence.
The predicate and sequence have explicit arithmetic definability witnesses;
the proof uses PA induction and applies to nonstandard lengths as well. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.FinitePropagation
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder
variable {A : Type*} [L_arith.Structure A]

theorem backward (hPA : A ⊨ PA) {P : A → A → Prop} {cursor : A → A}
    (predicate : Definable2 A P) (sequence : DefinableFun1 A cursor) (length : A)
    (step : ∀ i, ltA A i length →
      P (succA A i) (cursor (succA A i)) → P i (cursor i))
    (last : P length (cursor length)) : P (zeroA A) (cursor (zeroA A)) := by
  apply Classical.byContradiction
  intro initial
  have defined : Definable1 A (fun i => leA A i length → ¬P i (cursor i)) :=
    (FiniteDefinable.app₂ definable_le (.proj 0) (.const length)).imp
      (FiniteDefinable.app₂ predicate (.proj 0) sequence).not
  have excludes : ∀ i, leA A i length → ¬P i (cursor i) := by
    apply Definable1.induction hPA defined
    · exact fun _ => initial
    · intro i ih bound holds
      have before : ltA A i length := pa_lt_of_lt_of_le hPA
        ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA i)) bound
      exact ih ((pa_lt_iff_le_and_ne hPA).mp before).1 (step i before holds)
  exact excludes length (pa_le_refl hPA length) last

theorem backward_beta (hPA : A ⊨ PA) {P : A → A → Prop}
    (predicate : Definable2 A P) (a b length : A)
    (step : ∀ i, ltA A i length →
      P (succA A i) (betaA A a b (succA A i)) → P i (betaA A a b i))
    (last : P length (betaA A a b length)) : P (zeroA A) (betaA A a b (zeroA A)) :=
  backward hPA predicate (DefinableFun1.beta hPA a b) length step last

end OpenTuring.Arithmetic.Model.FinitePropagation
