module
public import OpenTuring.FirstOrder.RelationalTerms
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Inclusion of an internally relational language without changing numeric
syntax codes. The source may have arbitrary internally coded formulas; its
function-symbol predicate is empty even at nonstandard codes. The target may
have functions, but every source relation code is also a target relation code.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.RelationalCodeInclusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]
variable [RelationalLanguage S V]

theorem term {n t : V} (valid : IsSemiterm S n t) : IsSemiterm T n t := by
  rcases (OpenTuring.RelationalTerms.term_cases (RelationalLanguage.noFunc (L := S))).mp valid with
    ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ <;> simp [*]

theorem uterm {t : V} (valid : IsUTerm S t) : IsUTerm T t :=
  (term (T := T) valid.isSemiterm).isUTerm

theorem termVec {k n v : V} (valid : IsSemitermVec S k n v) : IsSemitermVec T k n v := by
  refine ⟨⟨valid.isUTerm.lh,fun i hi => uterm (T := T) (valid.nth hi).isUTerm⟩,?_⟩
  intro i hi
  exact (term (T := T) (valid.nth hi)).bv

theorem utermVec {k v : V} (valid : IsUTermVec S k v) : IsUTermVec T k v :=
  ⟨valid.lh,fun _i hi => uterm (valid.nth hi)⟩

theorem termShift_eq {t : V} (valid : IsUTerm S t) : termShift S t = termShift T t := by
  rcases (OpenTuring.RelationalTerms.term_cases (RelationalLanguage.noFunc (L := S))).mp
    valid.isSemiterm with ⟨i,_,rfl⟩ | ⟨i,rfl⟩ <;> simp

theorem termBShift_eq {t : V} (valid : IsUTerm S t) : termBShift S t = termBShift T t := by
  rcases (OpenTuring.RelationalTerms.term_cases (RelationalLanguage.noFunc (L := S))).mp
    valid.isSemiterm with ⟨i,_,rfl⟩ | ⟨i,rfl⟩ <;> simp

theorem termSubst_eq (w : V) {t : V} (valid : IsUTerm S t) : termSubst S w t = termSubst T w t := by
  rcases (OpenTuring.RelationalTerms.term_cases (RelationalLanguage.noFunc (L := S))).mp
    valid.isSemiterm with ⟨i,_,rfl⟩ | ⟨i,rfl⟩ <;> simp

theorem termShiftVec_eq {k v : V} (valid : IsUTermVec S k v) :
    termShiftVec S k v = termShiftVec T k v := by
  apply nth_ext' k (len_termShiftVec valid) (len_termShiftVec (utermVec valid))
  intro i hi
  rw [nth_termShiftVec valid hi,nth_termShiftVec (utermVec valid) hi]
  exact termShift_eq (valid.nth hi)

theorem termBShiftVec_eq {k v : V} (valid : IsUTermVec S k v) :
    termBShiftVec S k v = termBShiftVec T k v := by
  apply nth_ext' k (len_termBShiftVec valid) (len_termBShiftVec (utermVec valid))
  intro i hi
  rw [nth_termBShiftVec valid hi,nth_termBShiftVec (utermVec valid) hi]
  exact termBShift_eq (valid.nth hi)

theorem termSubstVec_eq (w : V) {k v : V} (valid : IsUTermVec S k v) :
    termSubstVec S k w v = termSubstVec T k w v := by
  apply nth_ext' k (len_termSubstVec valid) (len_termSubstVec (utermVec valid))
  intro i hi
  rw [nth_termSubstVec valid hi,nth_termSubstVec (utermVec valid) hi]
  exact termSubst_eq w (valid.nth hi)

theorem qVec_eq {k w : V} (valid : IsUTermVec S k w) : qVec S w = qVec T w := by
  simp only [qVec]
  rw [termBShiftVec_eq (T := T) (by simpa only [valid.lh] using valid)]

variable (relations : ∀ k r : V, S.IsRel k r → T.IsRel k r)

include relations in
/-- This is induction inside the arithmetic model, not on external syntax. -/
theorem formula {n p : V} (valid : IsSemiformula S n p) : IsSemiformula T n p := by
  refine IsSemiformula.sigma1_structural_induction
    (P := fun n p => IsSemiformula T n p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ valid
  · intro n k r v hr hv
    exact IsSemiformula.rel.mpr ⟨relations k r hr,termVec hv⟩
  · intro n k r v hr hv
    exact IsSemiformula.nrel.mpr ⟨relations k r hr,termVec hv⟩
  · intro n; simp
  · intro n; simp
  · intro n p q _ _ hp hq; exact IsSemiformula.and.mpr ⟨hp,hq⟩
  · intro n p q _ _ hp hq; exact IsSemiformula.or.mpr ⟨hp,hq⟩
  · intro n p _ hp; exact IsSemiformula.all.mpr hp
  · intro n p _ hp; exact IsSemiformula.exs.mpr hp

include relations in
theorem neg_eq {n p : V} (valid : IsSemiformula S n p) : neg S p = neg T p := by
  refine IsSemiformula.sigma1_structural_induction
    (P := fun _ p => neg S p = neg T p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ valid
  · intro n k r v hr hv
    rw [neg_rel hr hv.isUTerm,neg_rel (relations k r hr) (utermVec hv.isUTerm)]
  · intro n k r v hr hv
    rw [neg_nrel hr hv.isUTerm,neg_nrel (relations k r hr) (utermVec hv.isUTerm)]
  · intro n; simp
  · intro n; simp
  · intro n p q hp hq ihp ihq
    rw [neg_and hp.isUFormula hq.isUFormula,
      neg_and (formula relations hp).isUFormula (formula relations hq).isUFormula,ihp,ihq]
  · intro n p q hp hq ihp ihq
    rw [neg_or hp.isUFormula hq.isUFormula,
      neg_or (formula relations hp).isUFormula (formula relations hq).isUFormula,ihp,ihq]
  · intro n p hp ih
    rw [neg_all hp.isUFormula,neg_all (formula relations hp).isUFormula,ih]
  · intro n p hp ih
    rw [neg_ex hp.isUFormula,neg_ex (formula relations hp).isUFormula,ih]

include relations in
theorem shift_eq {n p : V} (valid : IsSemiformula S n p) : shift S p = shift T p := by
  refine IsSemiformula.sigma1_structural_induction
    (P := fun _ p => shift S p = shift T p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ valid
  · intro n k r v hr hv
    rw [shift_rel hr hv.isUTerm,shift_rel (relations k r hr) (utermVec hv.isUTerm),termShiftVec_eq (T := T) hv.isUTerm]
  · intro n k r v hr hv
    rw [shift_nrel hr hv.isUTerm,shift_nrel (relations k r hr) (utermVec hv.isUTerm),termShiftVec_eq (T := T) hv.isUTerm]
  · intro n; simp
  · intro n; simp
  · intro n p q hp hq ihp ihq
    rw [shift_and hp.isUFormula hq.isUFormula,
      shift_and (formula relations hp).isUFormula (formula relations hq).isUFormula,ihp,ihq]
  · intro n p q hp hq ihp ihq
    rw [shift_or hp.isUFormula hq.isUFormula,
      shift_or (formula relations hp).isUFormula (formula relations hq).isUFormula,ihp,ihq]
  · intro n p hp ih
    rw [shift_all hp.isUFormula,shift_all (formula relations hp).isUFormula,ih]
  · intro n p hp ih
    rw [shift_exs hp.isUFormula,shift_exs (formula relations hp).isUFormula,ih]

end OpenTuring.FirstOrder.RelationalCodeInclusion
