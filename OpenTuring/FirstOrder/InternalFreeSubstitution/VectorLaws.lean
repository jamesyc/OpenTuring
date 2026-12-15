module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.TermLaws

/-! The term substitution laws applied to internally finite argument vectors. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem terms_identity {count ts : V} (formed : IsUTermVec L count ts) :
    terms L count 0 0 ts = ts := by
  apply nth_ext' count (length_terms formed _ _) formed.lh.symm
  intro i within
  rw [nth_terms formed within,term_identity (formed.nth within)]

theorem terms_shift {count ts : V} (formed : IsUTermVec L count ts) :
    terms L count 0 1 ts = termShiftVec L count ts := by
  apply nth_ext' count (length_terms formed _ _) (len_termShiftVec formed)
  intro i within
  rw [nth_terms formed within,nth_termShiftVec formed within,term_shift (formed.nth within)]

theorem terms_of_shift_cons (head tail offset : V) {count ts : V}
    (formed : IsUTermVec L count ts) :
    terms L count (head ∷ tail) offset (termShiftVec L count ts) =
      terms L count tail offset ts := by
  apply nth_ext' count (length_terms formed.termShiftVec _ _) (length_terms formed _ _)
  intro i within
  rw [nth_terms formed.termShiftVec within,nth_termShiftVec formed within,
    nth_terms formed within,term_of_shift_cons head tail offset (formed.nth within)]

theorem terms_of_shift_nil (offset : V) {count ts : V}
    (formed : IsUTermVec L count ts) :
    terms L count 0 offset (termShiftVec L count ts) = terms L count 0 (offset+1) ts := by
  apply nth_ext' count (length_terms formed.termShiftVec _ _) (length_terms formed _ _)
  intro i within
  rw [nth_terms formed.termShiftVec within,nth_termShiftVec formed within,
    nth_terms formed within,term_of_shift_nil offset (formed.nth within)]

theorem terms_lift {values count ts : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTermVec L count ts) :
    terms L count (^&0 ∷ termShiftVec L (len values) values) (offset+1)
      (termShiftVec L count ts) = termShiftVec L count (terms L count values offset ts) := by
  apply nth_ext' count (length_terms formed.termShiftVec _ _)
    (len_termShiftVec (terms_isUTerm environment offset formed))
  intro i within
  rw [nth_terms formed.termShiftVec within,nth_termShiftVec formed within,
    nth_termShiftVec (terms_isUTerm environment offset formed) within,
    nth_terms formed within,term_lift environment offset (formed.nth within)]

end OpenTuring.FirstOrder.InternalFreeSubstitution
