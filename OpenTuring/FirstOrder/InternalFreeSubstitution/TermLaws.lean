module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.Terms

/-! Algebraic laws of internal free-parameter substitution. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem term_isUTerm {values t : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTerm L t) : IsUTerm L (term L values offset t) :=
  (term_valid environment offset formed.isSemiterm).isUTerm

theorem terms_isUTerm {values count ts : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTermVec L count ts) : IsUTermVec L count (terms L count values offset ts) :=
  (terms_valid environment offset formed.isSemitermVec).isUTerm

@[simp] theorem assign_nil (offset x : V) : assign 0 offset x = ^&(x+offset) := by
  simp [assign]

@[simp] theorem assign_cons_zero (head tail offset : V) : assign (head ∷ tail) offset 0 = head := by
  simp [assign]

theorem assign_cons_succ (head tail offset x : V) :
    assign (head ∷ tail) offset (x+1) = assign tail offset x := by
  simp only [assign,len_adjoin,add_lt_add_iff_right,nth_adjoin_succ]
  split_ifs
  · rfl
  · rw [FFL.FirstOrder.Arithmetic.add_sub_add]

theorem term_congr {values₁ offset₁ values₂ offset₂ t : V}
    (same : ∀ x, assign values₁ offset₁ x = assign values₂ offset₂ x)
    (formed : IsUTerm L t) : term L values₁ offset₁ t = term L values₂ offset₂ t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simpa using same x
  · intro k f ts symbol args ih
    rw [term_func _ _ symbol args,term_func _ _ symbol args]
    congr 1
    apply nth_ext' k (length_terms args _ _) (length_terms args _ _)
    intro i within
    rw [nth_terms args within,nth_terms args within,ih i within]

theorem term_identity {t : V} (formed : IsUTerm L t) : term L 0 0 t = t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp
  · intro k f ts symbol args ih
    rw [term_func _ _ symbol args]
    congr 1
    apply nth_ext' k (length_terms args _ _) args.lh.symm
    intro i within
    rw [nth_terms args within,ih i within]

theorem term_shift {t : V} (formed : IsUTerm L t) : term L 0 1 t = termShift L t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp
  · intro k f ts symbol args ih
    rw [term_func _ _ symbol args,termShift_func symbol args]
    congr 1
    apply nth_ext' k (length_terms args _ _) (len_termShiftVec args)
    intro i within
    rw [nth_terms args within,nth_termShiftVec args within,ih i within]

theorem term_of_shift_cons (head tail offset : V) {t : V} (formed : IsUTerm L t) :
    term L (head ∷ tail) offset (termShift L t) = term L tail offset t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp only [termShift_fvar,term_fvar,assign_cons_succ]
  · intro k f ts symbol args ih
    rw [termShift_func symbol args,term_func _ _ symbol args.termShiftVec,term_func _ _ symbol args]
    congr 1
    apply nth_ext' k (length_terms args.termShiftVec _ _) (length_terms args _ _)
    intro i within
    rw [nth_terms args.termShiftVec within,nth_terms args within,
      nth_termShiftVec args within,ih i within]

theorem term_of_shift_nil (offset : V) {t : V} (formed : IsUTerm L t) :
    term L 0 offset (termShift L t) = term L 0 (offset+1) t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x; simp [add_comm,add_left_comm]
  · intro k f ts symbol args ih
    rw [termShift_func symbol args,term_func _ _ symbol args.termShiftVec,term_func _ _ symbol args]
    congr 1
    apply nth_ext' k (length_terms args.termShiftVec _ _) (length_terms args _ _)
    intro i within
    rw [nth_terms args.termShiftVec within,nth_terms args within,
      nth_termShiftVec args within,ih i within]

/-- Introducing a fresh eigenparameter extends the finite environment by one
identity entry and shifts every previous assigned term. -/
theorem assign_lift {values : V} (formed : IsUTermVec L (len values) values)
    (offset x : V) :
    assign (^&0 ∷ termShiftVec L (len values) values) (offset+1) (x+1) =
      termShift L (assign values offset x) := by
  rw [assign_cons_succ]
  simp only [assign,len_termShiftVec formed]
  split_ifs with small
  · exact nth_termShiftVec formed small
  · rw [termShift_fvar]
    congr 1
    ac_rfl

theorem term_lift {values t : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUTerm L t) :
    term L (^&0 ∷ termShiftVec L (len values) values) (offset+1) (termShift L t) =
      termShift L (term L values offset t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z; simp
  · intro x
    simp only [termShift_fvar,term_fvar]
    exact assign_lift environment.isUTerm offset x
  · intro k f ts symbol args ih
    rw [termShift_func symbol args,term_func _ _ symbol args.termShiftVec,
      term_func _ _ symbol args,termShift_func symbol (terms_isUTerm environment offset args)]
    congr 1
    apply nth_ext' k (length_terms args.termShiftVec _ _)
      (len_termShiftVec (terms_isUTerm environment offset args))
    intro i within
    rw [nth_terms args.termShiftVec within,nth_termShiftVec args within,
      nth_termShiftVec (terms_isUTerm environment offset args) within,
      nth_terms args within,ih i within]

end OpenTuring.FirstOrder.InternalFreeSubstitution
