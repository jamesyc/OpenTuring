module
public import OpenTuring.FirstOrder.InternalTermEvaluation.Basic

/-! Substitution and variable-shift laws for internal algebra evaluation. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (algebra : Algebra V)

theorem eval_shift (bounds default : V) {t : V} (formed : IsUTerm L t) :
    algebra.eval L bounds default (termShift L t) = algebra.eval L bounds default t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp
  · intro k symbol ts function args ih
    rw [termShift_func function args,algebra.eval_func _ _ function args.termShiftVec,
      algebra.eval_func _ _ function args]
    congr 1
    apply nth_ext' k (algebra.length_evalVec args.termShiftVec _ _) (algebra.length_evalVec args _ _)
    intro i within
    rw [algebra.nth_evalVec args.termShiftVec within,nth_termShiftVec args within,
      algebra.nth_evalVec args within,ih i within]

theorem evalVec_shift (bounds default : V) {count ts : V} (formed : IsUTermVec L count ts) :
    algebra.evalVec L count bounds default (termShiftVec L count ts) =
      algebra.evalVec L count bounds default ts := by
  apply nth_ext' count (algebra.length_evalVec formed.termShiftVec _ _) (algebra.length_evalVec formed _ _)
  intro i within
  rw [algebra.nth_evalVec formed.termShiftVec within,nth_termShiftVec formed within,
    algebra.nth_evalVec formed within,algebra.eval_shift _ _ (formed.nth within)]

theorem eval_bShift (head bounds default : V) {t : V} (formed : IsUTerm L t) :
    algebra.eval L (head ∷ bounds) default (termBShift L t) = algebra.eval L bounds default t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp
  · intro k symbol ts function args ih
    rw [termBShift_func function args,algebra.eval_func _ _ function args.termBShiftVec,
      algebra.eval_func _ _ function args]
    congr 1
    apply nth_ext' k (algebra.length_evalVec args.termBShiftVec _ _) (algebra.length_evalVec args _ _)
    intro i within
    rw [algebra.nth_evalVec args.termBShiftVec within,nth_termBShiftVec args within,
      algebra.nth_evalVec args within,ih i within]

theorem evalVec_bShift (head bounds default : V) {count ts : V} (formed : IsUTermVec L count ts) :
    algebra.evalVec L count (head ∷ bounds) default (termBShiftVec L count ts) =
      algebra.evalVec L count bounds default ts := by
  apply nth_ext' count (algebra.length_evalVec formed.termBShiftVec _ _) (algebra.length_evalVec formed _ _)
  intro i within
  rw [algebra.nth_evalVec formed.termBShiftVec within,nth_termBShiftVec formed within,
    algebra.nth_evalVec formed within,algebra.eval_bShift _ _ _ (formed.nth within)]

theorem eval_congr_bounds {scope t first second : V} (default : V)
    (formed : IsSemiterm L scope t) (same : ∀ i < scope, first.[i] = second.[i]) :
    algebra.eval L first default t = algebra.eval L second default t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z within; simpa using same z within
  · intro x; simp
  · intro k symbol ts function args ih
    rw [algebra.eval_func _ _ function args.isUTerm,algebra.eval_func _ _ function args.isUTerm]
    congr 1
    apply nth_ext' k (algebra.length_evalVec args.isUTerm _ _) (algebra.length_evalVec args.isUTerm _ _)
    intro i within
    rw [algebra.nth_evalVec args.isUTerm within,algebra.nth_evalVec args.isUTerm within,ih i within]

theorem eval_closed (first second default : V) {t : V} (formed : IsTerm L t) :
    algebra.eval L first default t = algebra.eval L second default t :=
  algebra.eval_congr_bounds default formed (by intro i within; simp at within)

theorem eval_subst (bounds default : V) {scope target replacement t : V}
    (formed : IsSemiterm L scope t) (substitution : IsSemitermVec L scope target replacement) :
    algebra.eval L bounds default (termSubst L replacement t) =
      algebra.eval L (algebra.evalVec L scope bounds default replacement) default t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z within
    rw [termSubst_bvar,algebra.eval_bvar,algebra.nth_evalVec substitution.isUTerm within]
  · intro x; simp
  · intro k symbol ts function args ih
    rw [termSubst_func function args.isUTerm,
      algebra.eval_func _ _ function (substitution.termSubstVec args).isUTerm,
      algebra.eval_func _ _ function args.isUTerm]
    congr 1
    apply nth_ext' k (algebra.length_evalVec (substitution.termSubstVec args).isUTerm _ _)
      (algebra.length_evalVec args.isUTerm _ _)
    intro i within
    rw [algebra.nth_evalVec (substitution.termSubstVec args).isUTerm within,
      nth_termSubstVec args.isUTerm within,algebra.nth_evalVec args.isUTerm within,ih i within]

theorem evalVec_subst (bounds default : V) {count scope target replacement ts : V}
    (formed : IsSemitermVec L count scope ts)
    (substitution : IsSemitermVec L scope target replacement) :
    algebra.evalVec L count bounds default (termSubstVec L count replacement ts) =
      algebra.evalVec L count (algebra.evalVec L scope bounds default replacement) default ts := by
  apply nth_ext' count (algebra.length_evalVec (substitution.termSubstVec formed).isUTerm _ _)
    (algebra.length_evalVec formed.isUTerm _ _)
  intro i within
  rw [algebra.nth_evalVec (substitution.termSubstVec formed).isUTerm within,
    nth_termSubstVec formed.isUTerm within,algebra.nth_evalVec formed.isUTerm within,
    algebra.eval_subst _ _ (formed.nth within) substitution]

end OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
