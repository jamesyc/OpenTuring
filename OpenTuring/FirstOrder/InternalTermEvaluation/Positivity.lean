module
public import OpenTuring.FirstOrder.InternalTermEvaluation.Basic

/-! Positive values of arbitrary internally coded terms. This is an internal
syntax induction, so the result applies without a standard-length assumption
on the term. Positivity is required only for recognized operation symbols. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (algebra : Algebra V)

def PreservesPositive (L : Language) [L.Encodable] [L.LORDefinable] : Prop :=
  ∀ arity symbol values, L.IsFunc arity symbol → len values = arity →
    (∀ i < arity, 0 < values.[i]) → 0 < algebra.operation arity symbol values

theorem eval_positive (operations : algebra.PreservesPositive L)
    (bounds default : V) (positiveDefault : 0 < default) {scope t : V}
    (positiveBounds : ∀ i < scope, 0 < bounds.[i]) (formed : IsSemiterm L scope t) :
    0 < algebra.eval L bounds default t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro i within; simpa using positiveBounds i within
  · intro i; simpa using positiveDefault
  · intro k symbol arguments recognized valid ih
    rw [algebra.eval_func bounds default recognized valid.isUTerm]
    apply operations k symbol _ recognized (algebra.length_evalVec valid.isUTerm bounds default)
    intro i within
    rw [algebra.nth_evalVec valid.isUTerm within]
    exact ih i within

theorem closed_positive (operations : algebra.PreservesPositive L)
    (bounds default : V) (positiveDefault : 0 < default) {t : V} (formed : IsTerm L t) :
    0 < algebra.eval L bounds default t :=
  algebra.eval_positive operations bounds default positiveDefault (by intro i within; simp at within) formed

end OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
