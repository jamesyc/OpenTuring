module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.TermLaws

/-! Free-parameter substitution commutes with the existing operations on bound
variables. The environment terms are closed with respect to bound indices. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

 theorem bound_subst_closed {t : V} (formed : IsTerm L t) (replacement : V) :
    termSubst L replacement t = t :=
  termSubst_eq_self formed (by intro i within; simp at within)

 theorem bound_shift_closed {t : V} (formed : IsTerm L t) : termBShift L t = t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z within; simp at within
  · intro x; simp
  · intro k f ts symbol args ih
    rw [termBShift_func symbol args.isUTerm]
    congr 1
    apply nth_ext' k (len_termBShiftVec args.isUTerm) args.lh
    intro i within
    rw [nth_termBShiftVec args.isUTerm within,ih i within]

 theorem term_bound_shift {values t : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTerm L t) :
    term L values offset (termBShift L t) = termBShift L (term L values offset t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x
    simp only [termBShift_fvar,term_fvar]
    exact (bound_shift_closed (assign_term environment offset x)).symm
  · intro k f ts symbol args ih
    rw [termBShift_func symbol args,term_func _ _ symbol args.termBShiftVec,
      term_func _ _ symbol args,termBShift_func symbol (terms_isUTerm environment offset args)]
    congr 1
    apply nth_ext' k (length_terms args.termBShiftVec _ _)
      (len_termBShiftVec (terms_isUTerm environment offset args))
    intro i within
    rw [nth_terms args.termBShiftVec within,nth_termBShiftVec args within,
      nth_termBShiftVec (terms_isUTerm environment offset args) within,nth_terms args within,
      ih i within]

 theorem terms_bound_shift {values count ts : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTermVec L count ts) :
    terms L count values offset (termBShiftVec L count ts) =
      termBShiftVec L count (terms L count values offset ts) := by
  apply nth_ext' count (length_terms formed.termBShiftVec _ _)
    (len_termBShiftVec (terms_isUTerm environment offset formed))
  intro i within
  rw [nth_terms formed.termBShiftVec within,nth_termBShiftVec formed within,
    nth_termBShiftVec (terms_isUTerm environment offset formed) within,nth_terms formed within,
    term_bound_shift environment offset (formed.nth within)]

 theorem term_bound_subst {values n m replacement t : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (substitution : IsSemitermVec L n m replacement) (formed : IsSemiterm L n t) :
    term L values offset (termSubst L replacement t) =
      termSubst L (terms L n values offset replacement) (term L values offset t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z within
    simp only [termSubst_bvar,term_bvar,nth_terms substitution.isUTerm within]
  · intro x
    simp only [termSubst_fvar,term_fvar]
    exact (bound_subst_closed (assign_term environment offset x) _).symm
  · intro k f ts symbol args ih
    rw [termSubst_func symbol args.isUTerm,
      term_func _ _ symbol (substitution.termSubstVec args).isUTerm,
      term_func _ _ symbol args.isUTerm,
      termSubst_func symbol (terms_valid environment offset args).isUTerm]
    congr 1
    apply nth_ext' k (length_terms (substitution.termSubstVec args).isUTerm _ _)
      (len_termSubstVec (terms_valid environment offset args).isUTerm)
    intro i within
    rw [nth_terms (substitution.termSubstVec args).isUTerm within,
      nth_termSubstVec args.isUTerm within,
      nth_termSubstVec (terms_valid environment offset args).isUTerm within,
      nth_terms args.isUTerm within,ih i within]

 theorem terms_bound_subst {values count n m replacement ts : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (substitution : IsSemitermVec L n m replacement) (formed : IsSemitermVec L count n ts) :
    terms L count values offset (termSubstVec L count replacement ts) =
      termSubstVec L count (terms L n values offset replacement) (terms L count values offset ts) := by
  apply nth_ext' count (length_terms (substitution.termSubstVec formed).isUTerm _ _)
    (len_termSubstVec (terms_valid environment offset formed).isUTerm)
  intro i within
  rw [nth_terms (substitution.termSubstVec formed).isUTerm within,
    nth_termSubstVec formed.isUTerm within,
    nth_termSubstVec (terms_valid environment offset formed).isUTerm within,
    nth_terms formed.isUTerm within,term_bound_subst environment offset substitution (formed.nth within)]

 theorem terms_qVec {values n m replacement : V}
    (environment : IsTermVec L (len values) values) (offset : V)
    (substitution : IsSemitermVec L n m replacement) :
    terms L (n+1) values offset (qVec L replacement) =
      qVec L (terms L n values offset replacement) := by
  simp only [qVec,substitution.lh,length_terms substitution.isUTerm]
  rw [terms_cons (by simp) substitution.isUTerm.termBShiftVec,term_bvar,
    terms_bound_shift environment offset substitution.isUTerm]

end OpenTuring.FirstOrder.InternalFreeSubstitution
